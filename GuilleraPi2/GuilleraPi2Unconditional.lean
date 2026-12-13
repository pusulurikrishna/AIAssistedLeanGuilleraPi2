module

public import GuilleraPi2.PeriodicCarlson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Data.Nat.Choose.Central

public section

/-!
# Unconditional Formal Proofs of Guillera's `1 / π²` Identities

This file contains **zero-hypothesis**, self-contained formal proofs in Lean 4 of Jesús
Guillera's two 2002 Ramanujan-type series for `1 / π²`:

1. `guillera_120_series_identity`:
   `∑' n : ℕ, ((120 * n^2 + 34 * n + 3) / 2^(16*n)) * C(4n, 2n) * C(2n, n)^4 = 32 / π²`
2. `guillera_820_series_identity`:
   `∑' n : ℕ, ((-1)^n * (820 * n^2 + 180 * n + 13) / 2^(20*n)) * C(2n, n)^5 = 128 / π²`

Only the final two theorems (`guillera_120_series_identity` and `guillera_820_series_identity`)
need to be inspected if treating the internal Lean proof as a kernel-checked black box.

## Proof Architecture
1. **Pole-free WZ pair (`gG`, `gF`)** on `{k : ℂ | -(1 / 2 : ℝ) < k.re}` with prefactor
   `gPref k = (Γ(k + 1/2) / Γ(k + 1)) ^ 2`. No negative-argument `Gamma` calls are ever needed.
2. **Exact algebraic WZ certificate**: `gF (n + 1) k - gF n k = gG n (k + 1) - gG n k`.
3. **Beta-integral prefactor bound & split-product strip bound** on `0 ≤ k.re ≤ 1` yielding
   `‖gSum k‖ ≤ C * exp (3 * |k.im|)` with `3 < 2 * π`.
4. **`PeriodicCarlson.periodic_carlson_strip`** yields `gSum 0 = gSum (1 / 2) = 32 / π²`,
   proving `guillera_120_series_identity`.
5. **Finite diagonal WZ telescoping** yields
   `∑ n ∈ range N, (gG n n + gF (n + 1) n) = ∑ n ∈ range N, gG n 0 + ∑ k ∈ range N, gF N k`,
   with uniform `(1/16)^N` bound on `|gF N k|` for `0 ≤ k < N`, proving
   `guillera_820_series_identity`.
-/

noncomputable section

namespace GuilleraPi2.GuilleraPi2Unconditional

open Complex Filter Metric Set Topology

/-! ## Section 1: Elementary Combinatorial & Pochhammer Preliminaries -/

/-- Rising Pochhammer symbol over `ℝ`. -/
@[expose] public def pochhammer (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => pochhammer q n * (q + (n : ℝ))

theorem pochhammer_zero (q : ℝ) : pochhammer q 0 = 1 := rfl
theorem pochhammer_succ (q : ℝ) (n : ℕ) :
    pochhammer q (n + 1) = pochhammer q n * (q + (n : ℝ)) := rfl

theorem pochhammer_one_eq_factorial (n : ℕ) :
    pochhammer 1 n = (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [pochhammer, ih, Nat.factorial_succ]
    push_cast
    ring

theorem pochhammer_half (n : ℕ) :
    pochhammer (1 / 2) n =
      (Nat.factorial (2 * n) : ℝ) / ((4 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [pochhammer, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ (2 * n), Nat.factorial_succ n]
    push_cast
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem centralBinom_mul_fac_sq (n : ℕ) :
    Nat.centralBinom n * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + n by omega)
  rw [show n + n - n = n by omega, ← two_mul] at hmul
  exact hmul

theorem pochhammer_half_div_factorial_eq_centralBinom (n : ℕ) :
    pochhammer (1 / 2) n / (Nat.factorial n : ℝ) =
      (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n := by
  rw [pochhammer_half]
  have hcb_r : (Nat.factorial (2 * n) : ℝ) =
      (Nat.centralBinom n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) := by
    exact_mod_cast (centralBinom_mul_fac_sq n).symm
  rw [hcb_r]
  field_simp

theorem centralBinom_le_pow4 (n : ℕ) : (Nat.centralBinom n : ℝ) ≤ (4 : ℝ) ^ n := by
  have h1 : Nat.centralBinom n ≤ 2 ^ (2 * n) := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.sum_range_choose (2 * n)]
    exact Finset.single_le_sum (f := fun k => Nat.choose (2 * n) k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have h2 : ((2 ^ (2 * n) : ℕ) : ℝ) = (4 : ℝ) ^ n := by
    push_cast
    rw [pow_mul]
    norm_num
  exact (Nat.cast_le.mpr h1).trans_eq h2

theorem centralBinom_pow4_div_pow12_le (n : ℕ) :
    (Nat.centralBinom n : ℝ) ^ 4 / (2 : ℝ) ^ (12 * n) ≤ (1 / 16 : ℝ) ^ n := by
  have h2n : (Nat.centralBinom n : ℝ) ≤ (4 : ℝ) ^ n := centralBinom_le_pow4 n
  have hpow : ((4 : ℝ) ^ n) ^ 4 = (2 : ℝ) ^ (8 * n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    ring_nf
  have hbd : (Nat.centralBinom n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (8 * n) :=
    (pow_le_pow_left₀ (by positivity) h2n 4).trans_eq hpow
  rw [div_le_iff₀ (by positivity)]
  calc
    (Nat.centralBinom n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (8 * n) := hbd
    _ = (1 / 16 : ℝ) ^ n * (2 : ℝ) ^ (12 * n) := by
      rw [show (2 : ℝ) ^ (12 * n) = ((2 : ℝ) ^ 12) ^ n by rw [← pow_mul], ← mul_pow,
        show (1 / 16 : ℝ) * (2 : ℝ) ^ 12 = (2 : ℝ) ^ 8 by norm_num, ← pow_mul]

theorem centralBinom_4n_mul_2n_pow4_le (n : ℕ) :
    ((Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ) ^ 4) / (2 : ℝ) ^ (16 * n) ≤
      (1 / 16 : ℝ) ^ n := by
  have h4n : (Nat.centralBinom (2 * n) : ℝ) ≤ (4 : ℝ) ^ (2 * n) := centralBinom_le_pow4 (2 * n)
  have h2n : (Nat.centralBinom n : ℝ) ≤ (4 : ℝ) ^ n := centralBinom_le_pow4 n
  have hpow : (4 : ℝ) ^ (2 * n) * ((4 : ℝ) ^ n) ^ 4 = (2 : ℝ) ^ (12 * n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    ring_nf
  have hbd : (Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (12 * n) := by
    calc
      (Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ) ^ 4
          ≤ (4 : ℝ) ^ (2 * n) * ((4 : ℝ) ^ n) ^ 4 := by
        refine mul_le_mul h4n (pow_le_pow_left₀ (by positivity) h2n 4) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (12 * n) := hpow
  rw [div_le_iff₀ (by positivity)]
  calc
    (Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (12 * n) := hbd
    _ = (1 / 16 : ℝ) ^ n * (2 : ℝ) ^ (16 * n) := by
      rw [show (2 : ℝ) ^ (16 * n) = ((2 : ℝ) ^ 16) ^ n by rw [← pow_mul], ← mul_pow,
        show (1 / 16 : ℝ) * (2 : ℝ) ^ 16 = (2 : ℝ) ^ 12 by norm_num, ← pow_mul]

theorem succ_sq_le_4_pow2 (n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
  have hnat : ∀ m : ℕ, (m + 1) ^ 2 ≤ 4 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      by_cases hm : m < 3
      · interval_cases m <;> norm_num
      · have hstep : (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
        calc
          (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := hstep
          _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (m + 1) := by ring
  exact_mod_cast hnat n

theorem succ_cube_le_8_pow2 (n : ℕ) : ((n : ℝ) + 1) ^ 3 ≤ 8 * (2 : ℝ) ^ n := by
  have hnat : ∀ m : ℕ, (m + 1) ^ 3 ≤ 8 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> norm_num
      · have hm6 : 4 ≤ m + 1 := by omega
        have hstep1 : (m + 2) ^ 3 = (m + 1) ^ 3 + 3 * (m + 1) ^ 2 + 3 * (m + 1) + 1 := by ring
        have hstep2 : 3 * (m + 1) + 1 ≤ (m + 1) ^ 2 := by
          have : 4 ≤ m + 1 := by omega
          nlinarith
        have hstep3 : 4 * (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by
          have : 4 * (m + 1) ^ 2 = (m + 1) ^ 2 * 4 := by ring
          rw [this, pow_succ]
          exact Nat.mul_le_mul_left _ hm6
        have hle : (m + 2) ^ 3 ≤ 2 * (m + 1) ^ 3 := by omega
        calc
          (m + 2) ^ 3 ≤ 2 * (m + 1) ^ 3 := hle
          _ ≤ 2 * (8 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
          _ = 8 * 2 ^ (m + 1) := by ring
  exact_mod_cast hnat n

theorem centralBinom_succ_eq (n : ℕ) :
    (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
  have hnat : Nat.centralBinom (n + 1) * (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by
    have := Nat.succ_mul_centralBinom_succ n
    linarith
  exact_mod_cast hnat

theorem pochhammer_half_2n_div_fac_sq (n : ℕ) :
    pochhammer (1 / 2) (2 * n) / ((Nat.factorial n : ℝ) ^ 2) =
      ((Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ)) / (2 : ℝ) ^ (4 * n) := by
  rw [pochhammer_half]
  have hcb2n : (Nat.factorial (2 * (2 * n)) : ℝ) =
      (Nat.centralBinom (2 * n) : ℝ) * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial (2 * n) : ℝ) := by
    exact_mod_cast (centralBinom_mul_fac_sq (2 * n)).symm
  have hcbn : (Nat.factorial (2 * n) : ℝ) =
      (Nat.centralBinom n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) := by
    exact_mod_cast (centralBinom_mul_fac_sq n).symm
  rw [hcb2n, hcbn]
  have hpow : (4 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (4 * n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    ring_nf
  rw [hpow]
  field_simp

/-! ## Section 2: Complex Pochhammer & Algebraic Shift Identities -/

/-- Complex Pochhammer symbol `(a)_n = a (a + 1) ⋯ (a + n - 1)`. -/
@[expose] public def cPoch (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => cPoch a n * (a + n)

@[simp] theorem cPoch_zero (a : ℂ) : cPoch a 0 = 1 := rfl
theorem cPoch_succ (a : ℂ) (n : ℕ) : cPoch a (n + 1) = cPoch a n * (a + n) := rfl

theorem cPoch_ofReal (a : ℝ) (n : ℕ) : cPoch (a : ℂ) n = ((pochhammer a n : ℝ) : ℂ) := by
  induction n with
  | zero => simp [cPoch, pochhammer]
  | succ n ih =>
    rw [cPoch_succ, ih, pochhammer]
    push_cast
    ring

theorem cPoch_zero_succ (n : ℕ) : cPoch 0 (n + 1) = 0 := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih => rw [cPoch_succ, ih, zero_mul]

theorem cPoch_add_one (a : ℂ) (n : ℕ) :
    a * cPoch (a + 1) n = cPoch a n * (a + n) := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    calc
      a * cPoch (a + 1) (n + 1) = (a * cPoch (a + 1) n) * (a + 1 + n) := by
        rw [cPoch_succ]; ring
      _ = (cPoch a n * (a + n)) * (a + 1 + n) := by rw [ih]
      _ = cPoch a (n + 1) * (a + ↑(n + 1)) := by
        rw [cPoch_succ]
        push_cast
        ring

theorem cPoch_sub_one_succ (a : ℂ) (m : ℕ) :
    cPoch (a - 1) (m + 1) = (a - 1) * cPoch a m := by
  have h := cPoch_add_one (a - 1) m
  have heq : (a - 1) + 1 = a := by ring
  rw [heq] at h
  rw [cPoch_succ, ← h]

theorem cPoch_ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) (n : ℕ) : cPoch a n ≠ 0 := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    rw [cPoch_succ]
    refine mul_ne_zero ih ?_
    intro h0
    have hre : (a + n).re = 0 := by rw [h0]; simp
    simp only [add_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem differentiable_cPoch (n : ℕ) : Differentiable ℂ (fun a : ℂ => cPoch a n) := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    change Differentiable ℂ (fun a : ℂ => cPoch a n * (a + n))
    exact ih.mul (differentiable_id.add (differentiable_const _))

/-! ## Section 3: Pole-Free WZ Pair Definitions (`gG`, `gF`) -/

/-- Analytic `k`-prefactor `(Γ(k + 1/2) / Γ(k + 1))²`. -/
@[expose] public def gPref (k : ℂ) : ℂ :=
  (Complex.Gamma (k + 1 / 2) / Complex.Gamma (k + 1)) ^ 2

/-- Purely `n`-dependent binomial multiplier `C(2n, n)³ / 2^(12n)`. -/
@[expose] public def gNCoeff (n : ℕ) : ℂ :=
  (((Nat.centralBinom n : ℝ) ^ 3 / (2 : ℝ) ^ (12 * n)) : ℝ)

/-- Degree-2 WZ polynomial `P(n, k) = 120n² + 84nk + 34n + 10k + 3`. -/
@[expose] public def gP (n : ℕ) (k : ℂ) : ℂ :=
  120 * (n : ℂ) ^ 2 + 84 * (n : ℂ) * k + 34 * (n : ℂ) + 10 * k + 3

/-- Core `k`-dependent Pochhammer block `cPoch (1/2 - k) (2n) / cPoch (k + 1) n ^ 2`. -/
@[expose] public def gT (n : ℕ) (k : ℂ) : ℂ :=
  cPoch (1 / 2 - k) (2 * n) / (cPoch (k + 1) n) ^ 2

/-- Pole-free WZ `G`-function. -/
@[expose] public def gG (n : ℕ) (k : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) * gP n k * gNCoeff n * gPref k * gT n k

/-- Pole-free WZ companion `F`-function (`gF 0 k = 0`). -/
@[expose] public def gF : ℕ → ℂ → ℂ
  | 0, _ => 0
  | m + 1, k =>
    (1 / (Real.pi : ℂ)) * (256 * ((m + 1 : ℕ) : ℂ) ^ 3) * gNCoeff (m + 1) * gPref k *
      (cPoch (1 / 2 - k) (2 * m + 1) / (cPoch (k + 1) (m + 1)) ^ 2)

@[simp] theorem gF_zero (k : ℂ) : gF 0 k = 0 := rfl

theorem gF_succ (m : ℕ) (k : ℂ) :
    gF (m + 1) k =
      (1 / (Real.pi : ℂ)) * (256 * ((m + 1 : ℕ) : ℂ) ^ 3) * gNCoeff (m + 1) * gPref k *
        (cPoch (1 / 2 - k) (2 * m + 1) / (cPoch (k + 1) (m + 1)) ^ 2) := rfl

/-- The complex series sum `g(k) = ∑' n, gG n k`. -/
@[expose] public def gSum (k : ℂ) : ℂ := ∑' n : ℕ, gG n k

theorem gNCoeff_succ (n : ℕ) :
    gNCoeff (n + 1) =
      gNCoeff n * ((2 * (n : ℂ) + 1) ^ 3 / (512 * ((n : ℂ) + 1) ^ 3)) := by
  have hcb := centralBinom_succ_eq n
  have hreal : (Nat.centralBinom (n + 1) : ℝ) ^ 3 / (2 : ℝ) ^ (12 * (n + 1)) =
      ((Nat.centralBinom n : ℝ) ^ 3 / (2 : ℝ) ^ (12 * n)) *
        ((2 * (n : ℝ) + 1) ^ 3 / (512 * ((n : ℝ) + 1) ^ 3)) := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (12 * (n + 1)) = (2 : ℝ) ^ (12 * n) * 4096 := by
      rw [mul_add, mul_one, pow_add]
      norm_num
    rw [h2]
    have hcb3 : (Nat.centralBinom (n + 1) : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3 =
        8 * (2 * (n : ℝ) + 1) ^ 3 * (Nat.centralBinom n : ℝ) ^ 3 := by
      calc
        (Nat.centralBinom (n + 1) : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3
            = ((Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) ^ 3 := by ring
        _ = (2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) ^ 3 := by rw [hcb]
        _ = 8 * (2 * (n : ℝ) + 1) ^ 3 * (Nat.centralBinom n : ℝ) ^ 3 := by ring
    field_simp
    calc
      (Nat.centralBinom (n + 1) : ℝ) ^ 3 * 512 * ((n : ℝ) + 1) ^ 3
          = 512 * ((Nat.centralBinom (n + 1) : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3) := by ring
      _ = 512 * (8 * (2 * (n : ℝ) + 1) ^ 3 * (Nat.centralBinom n : ℝ) ^ 3) := by rw [hcb3]
      _ = 4096 * (Nat.centralBinom n : ℝ) ^ 3 * (2 * (n : ℝ) + 1) ^ 3 := by ring
  unfold gNCoeff
  have hcoe := congrArg (fun x : ℝ => (x : ℂ)) hreal
  push_cast at hcoe ⊢
  exact hcoe

/-! ## Section 4: Exact Algebraic WZ Identity (`g_wz_eq`) -/

private theorem gPref_add_one {k : ℂ} (hk : -(1 / 2 : ℝ) < k.re) :
    gPref (k + 1) = gPref k * ((k + 1 / 2) / (k + 1)) ^ 2 := by
  have hk12 : k + 1 / 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this; linarith
  have hk1 : k + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this; linarith
  have hgk1 : Complex.Gamma (k + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h12 : Complex.Gamma ((k + 1) + 1 / 2) = (k + 1 / 2) * Complex.Gamma (k + 1 / 2) := by
    rw [show (k + 1) + 1 / 2 = (k + 1 / 2) + 1 by ring]
    exact Complex.Gamma_add_one _ hk12
  have h1 : Complex.Gamma ((k + 1) + 1) = (k + 1) * Complex.Gamma (k + 1) :=
    Complex.Gamma_add_one _ hk1
  unfold gPref
  rw [h12, h1]
  field_simp

private theorem g_wz_poly_zero (k : ℂ) :
    (1 / 2 : ℂ) * (1 / 2 - k) =
      (k + 1 / 2) ^ 2 * (10 * (k + 1) + 3) - (k + 1) ^ 2 * (10 * k + 3) := by
  ring

private theorem g_wz_poly_succ (N k : ℂ) :
    (1 / 2 : ℂ) * (2 * N + 1) ^ 3 * (2 * N - 1 / 2 - k) * (2 * N + 1 / 2 - k) -
        256 * N ^ 3 * (k + N + 1) ^ 2 =
      (k + 1 / 2) ^ 2 * (-1 / 2 - k) *
          (120 * N ^ 2 + 84 * N * (k + 1) + 34 * N + 10 * (k + 1) + 3) -
        (2 * N - 1 / 2 - k) * (k + N + 1) ^ 2 *
          (120 * N ^ 2 + 84 * N * k + 34 * N + 10 * k + 3) := by
  ring

private theorem g_wz_eq_zero {k : ℂ} (hk : -(1 / 2 : ℝ) < k.re) :
    gF 1 k - gF 0 k = gG 0 (k + 1) - gG 0 k := by
  have hk1 : k + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this; linarith
  have hF1 : gF 1 k =
      (1 / (Real.pi : ℂ)) * gPref k * ((1 / 2 : ℂ) * (1 / 2 - k) / (k + 1) ^ 2) := by
    rw [gF_succ 0 k, gNCoeff_succ 0]
    have hg0 : gNCoeff 0 = 1 := by unfold gNCoeff; norm_num
    rw [hg0]
    simp [cPoch]
    ring
  have hG0 : gG 0 k = (1 / (Real.pi : ℂ)) * gPref k * (10 * k + 3) := by
    unfold gG gP gT gNCoeff
    simp [cPoch]
    ring
  have hG0' : gG 0 (k + 1) =
      (1 / (Real.pi : ℂ)) * gPref k * ((k + 1 / 2) / (k + 1)) ^ 2 * (10 * (k + 1) + 3) := by
    unfold gG gP gT gNCoeff
    rw [gPref_add_one hk]
    simp [cPoch]
    ring
  rw [gF_zero, sub_zero, hF1, hG0', hG0]
  have hrat :
      (1 / 2 : ℂ) * (1 / 2 - k) / (k + 1) ^ 2 -
        (((k + 1 / 2) / (k + 1)) ^ 2 * (10 * (k + 1) + 3) - (10 * k + 3)) = 0 := by
    have hp := g_wz_poly_zero k
    field_simp
    linear_combination hp
  linear_combination (1 / (Real.pi : ℂ)) * gPref k * hrat

private theorem g_wz_eq_succ (m : ℕ) {k : ℂ} (hk : -(1 / 2 : ℝ) < k.re) :
    gF (m + 2) k - gF (m + 1) k = gG (m + 1) (k + 1) - gG (m + 1) k := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk1 : k + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this; linarith
  have hB_ne : cPoch (k + 1) (m + 1) ≠ 0 :=
    cPoch_ne_zero_of_re_pos (by simp; linarith) (m + 1)
  have hkm2_ne : k + ((m : ℂ) + 1) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this; linarith
  have hm2_ne : ((m : ℂ) + 2) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this; linarith
  set N : ℂ := (m : ℂ) + 1
  set A : ℂ := cPoch (1 / 2 - k) (2 * m + 1)
  set B : ℂ := cPoch (k + 1) (m + 1)
  set base : ℂ := (1 / (Real.pi : ℂ)) * gPref k * gNCoeff (m + 1) * A / B ^ 2
  have hN1 : ((m + 1 : ℕ) : ℂ) = N := by push_cast; rfl
  have hN2 : ((m + 2 : ℕ) : ℂ) = N + 1 := by push_cast; dsimp [N]; ring
  have hA2 : cPoch (1 / 2 - k) (2 * (m + 1)) = A * (2 * N - 1 / 2 - k) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, cPoch_succ]
    push_cast
    dsimp [A, N]
    ring
  have hA3 : cPoch (1 / 2 - k) (2 * (m + 1) + 1) =
      A * (2 * N - 1 / 2 - k) * (2 * N + 1 / 2 - k) := by
    rw [show 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 by omega, cPoch_succ, cPoch_succ]
    push_cast
    dsimp [A, N]
    ring
  have hA_sub : cPoch (1 / 2 - (k + 1)) (2 * (m + 1)) = (-1 / 2 - k) * A := by
    rw [show (1 / 2 - (k + 1) : ℂ) = (1 / 2 - k) - 1 by ring,
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega, cPoch_sub_one_succ]
    dsimp [A]
    ring
  have hB_succ : cPoch (k + 1) (m + 2) = B * (k + N + 1) := by
    rw [show m + 2 = (m + 1) + 1 by omega, cPoch_succ]
    push_cast
    dsimp [B, N]
    ring
  have hB_k1 : cPoch ((k + 1) + 1) (m + 1) = B * (k + N + 1) / (k + 1) := by
    have h := cPoch_add_one (k + 1) (m + 1)
    have h1 : k + 1 + ((m + 1 : ℕ) : ℂ) = k + N + 1 := by
      push_cast; dsimp [N]; ring
    rw [h1] at h
    dsimp [B]
    rw [← h]
    field_simp
  have hN2_ne : N + 1 ≠ 0 := by
    dsimp [N]
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hF2 : gF (m + 2) k =
      base * ((1 / 2 : ℂ) * (2 * N + 1) ^ 3 * (2 * N - 1 / 2 - k) * (2 * N + 1 / 2 - k) /
        (k + N + 1) ^ 2) := by
    rw [gF_succ (m + 1) k, gNCoeff_succ (m + 1), hA3, hB_succ, hN1, hN2]
    dsimp [base]
    field_simp
    ring
  have hF1 : gF (m + 1) k = base * (256 * N ^ 3) := by
    rw [gF_succ m k, hN1]
    dsimp [base, A, B]
    ring
  have hG1 : gG (m + 1) (k + 1) =
      base * ((k + 1 / 2) ^ 2 * (-1 / 2 - k) *
        (120 * N ^ 2 + 84 * N * (k + 1) + 34 * N + 10 * (k + 1) + 3) / (k + N + 1) ^ 2) := by
    unfold gG gP gT
    rw [gPref_add_one hk, hA_sub, hB_k1, hN1]
    dsimp [base]
    field_simp
  have hG0 : gG (m + 1) k =
      base * ((2 * N - 1 / 2 - k) * (120 * N ^ 2 + 84 * N * k + 34 * N + 10 * k + 3)) := by
    unfold gG gP gT
    rw [hA2, hN1]
    dsimp [base, A, B]
    ring
  rw [hF2, hF1, hG1, hG0]
  have hrat :
      ((1 / 2 : ℂ) * (2 * N + 1) ^ 3 * (2 * N - 1 / 2 - k) * (2 * N + 1 / 2 - k) /
          (k + N + 1) ^ 2 - 256 * N ^ 3) -
        ((k + 1 / 2) ^ 2 * (-1 / 2 - k) *
            (120 * N ^ 2 + 84 * N * (k + 1) + 34 * N + 10 * (k + 1) + 3) / (k + N + 1) ^ 2 -
          (2 * N - 1 / 2 - k) * (120 * N ^ 2 + 84 * N * k + 34 * N + 10 * k + 3)) = 0 := by
    have hp := g_wz_poly_succ N k
    field_simp
    linear_combination hp
  linear_combination base * hrat

theorem g_wz_eq (n : ℕ) {k : ℂ} (hk : -(1 / 2 : ℝ) < k.re) :
    gF (n + 1) k - gF n k = gG n (k + 1) - gG n k := by
  cases n with
  | zero => exact g_wz_eq_zero hk
  | succ m => exact g_wz_eq_succ m hk

/-! ## Section 5: Uniform Convergence, Holomorphicity & 1-Periodicity -/

private theorem differentiableOn_gPref :
    DifferentiableOn ℂ gPref {k : ℂ | -(1 / 2 : ℝ) < k.re} := by
  intro k hk
  change -(1 / 2 : ℝ) < k.re at hk
  have h12 : ∀ m : ℕ, k + 1 / 2 ≠ -(m : ℂ) := fun m hm => by
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd12 : DifferentiableAt ℂ (fun z => Complex.Gamma (z + 1 / 2)) k :=
    DifferentiableAt.comp (g := Complex.Gamma) (f := fun z : ℂ => z + 1 / 2) k
      (Complex.differentiableAt_Gamma _ h12) (by fun_prop)
  have hd1 : DifferentiableAt ℂ (fun z => (Complex.Gamma (z + 1))⁻¹) k :=
    DifferentiableAt.comp (g := fun s : ℂ => (Complex.Gamma s)⁻¹) (f := fun z : ℂ => z + 1) k
      (Complex.differentiable_one_div_Gamma (k + 1)) (by fun_prop)
  have hdiff : DifferentiableAt ℂ gPref k := by
    have heq : gPref = fun z : ℂ =>
        (Complex.Gamma (z + 1 / 2) * (Complex.Gamma (z + 1))⁻¹) ^ 2 := by
      ext z; unfold gPref; rw [div_eq_mul_inv]
    rw [heq]
    exact (hd12.mul hd1).pow 2
  exact hdiff.differentiableWithinAt

private theorem differentiableAt_gT (n : ℕ) {k : ℂ} (hk : -(1 / 2 : ℝ) < k.re) :
    DifferentiableAt ℂ (gT n) k := by
  have hnum : DifferentiableAt ℂ (fun z : ℂ => cPoch (1 / 2 - z) (2 * n)) k :=
    (differentiable_cPoch (2 * n) _).comp k (by fun_prop)
  have hden : DifferentiableAt ℂ (fun z : ℂ => (cPoch (z + 1) n) ^ 2) k :=
    ((differentiable_cPoch n _).comp k (by fun_prop)).pow 2
  have hden_ne : (cPoch (k + 1) n) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (cPoch_ne_zero_of_re_pos (by simp; linarith) n)
  exact hnum.div hden hden_ne

private theorem differentiableOn_gG (n : ℕ) :
    DifferentiableOn ℂ (gG n) {k : ℂ | -(1 / 2 : ℝ) < k.re} := by
  intro k hk
  have hT_diff : DifferentiableAt ℂ (gT n) k := differentiableAt_gT n hk
  have hP_diff : DifferentiableAt ℂ (gP n) k := by unfold gP; fun_prop
  have hPref : DifferentiableAt ℂ gPref k := by
    have hopen : IsOpen {z : ℂ | -(1 / 2 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact differentiableOn_gPref.differentiableAt (hopen.mem_nhds hk)
  have hdiff : DifferentiableAt ℂ (gG n) k := by
    unfold gG
    exact ((((differentiableAt_const _).mul hP_diff).mul (differentiableAt_const _)).mul hPref).mul
      hT_diff
  exact hdiff.differentiableWithinAt

private theorem continuousOn_gT (n : ℕ) :
    ContinuousOn (gT n) {k : ℂ | -(1 / 2 : ℝ) < k.re} :=
  fun _ hk => (differentiableAt_gT n hk).continuousAt.continuousWithinAt

private theorem norm_gP_le (n : ℕ) (k : ℂ) :
    ‖gP n k‖ ≤ 300 * ((n : ℝ) + 1) ^ 2 * (1 + ‖k‖) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk : 0 ≤ ‖k‖ := norm_nonneg k
  calc
    ‖gP n k‖ = ‖120 * (n : ℂ) ^ 2 + 84 * (n : ℂ) * k + 34 * (n : ℂ) + 10 * k + 3‖ := rfl
    _ ≤ ‖120 * (n : ℂ) ^ 2 + 84 * (n : ℂ) * k + 34 * (n : ℂ) + 10 * k‖ + ‖(3 : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ ‖120 * (n : ℂ) ^ 2 + 84 * (n : ℂ) * k + 34 * (n : ℂ)‖ + ‖10 * k‖ + 3 := by
      gcongr; exact norm_add_le _ _; norm_num
    _ ≤ ‖120 * (n : ℂ) ^ 2 + 84 * (n : ℂ) * k‖ + ‖34 * (n : ℂ)‖ + 10 * ‖k‖ + 3 := by
      gcongr
      · exact norm_add_le _ _
      · simp
    _ ≤ ‖120 * (n : ℂ) ^ 2‖ + ‖84 * (n : ℂ) * k‖ + 34 * (n : ℝ) + 10 * ‖k‖ + 3 := by
      gcongr
      · exact norm_add_le _ _
      · simp
    _ = 120 * (n : ℝ) ^ 2 + 84 * (n : ℝ) * ‖k‖ + 34 * (n : ℝ) + 10 * ‖k‖ + 3 := by
      simp [norm_pow]
    _ ≤ 300 * ((n : ℝ) + 1) ^ 2 * (1 + ‖k‖) := by nlinarith

private theorem gT_step_bound {R : ℝ} {n : ℕ} {k : ℂ} (hk_re : -(1 / 2 : ℝ) < k.re)
    (hk : ‖k‖ ≤ R) (hn : 8 * R + 8 ≤ (n : ℝ)) :
    ‖gT (n + 1) k‖ ≤ 9 * ‖gT n k‖ := by
  have hk_nonneg : 0 ≤ R := le_trans (norm_nonneg k) hk
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hB : cPoch (k + 1) n ≠ 0 := cPoch_ne_zero_of_re_pos (by simp; linarith) n
  have hkn1 : k + (n : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hratio : gT (n + 1) k = gT n k *
      (((1 / 2 - k + (2 * (n : ℂ))) * (1 / 2 - k + (2 * (n : ℂ) + 1))) /
        (k + (n : ℂ) + 1) ^ 2) := by
    unfold gT
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, cPoch_succ, cPoch_succ, cPoch_succ]
    have hc1 : (((2 * n : ℕ) : ℂ)) = 2 * (n : ℂ) := by push_cast; ring
    have hc2 : (((2 * n + 1 : ℕ) : ℂ)) = 2 * (n : ℂ) + 1 := by push_cast; ring
    rw [hc1, hc2, show k + 1 + (n : ℂ) = k + (n : ℂ) + 1 by ring]
    field_simp
  have hnum1 : ‖1 / 2 - k + (2 * (n : ℂ))‖ ≤ (9 / 4 : ℝ) * ((n : ℝ) + 1) := by
    calc
      ‖1 / 2 - k + (2 * (n : ℂ))‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖k‖ + ‖2 * (n : ℂ)‖ := by
        have t1 := norm_add_le (1 / 2 - k) (2 * (n : ℂ))
        have t2 := norm_sub_le (1 / 2 : ℂ) k
        linarith
      _ ≤ 1 / 2 + R + 2 * (n : ℝ) := by
        have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have h2n : ‖2 * (n : ℂ)‖ = 2 * (n : ℝ) := by simp
        linarith
      _ ≤ (9 / 4 : ℝ) * ((n : ℝ) + 1) := by linarith
  have hnum2 : ‖1 / 2 - k + (2 * (n : ℂ) + 1)‖ ≤ (9 / 4 : ℝ) * ((n : ℝ) + 1) := by
    calc
      ‖1 / 2 - k + (2 * (n : ℂ) + 1)‖ ≤ ‖3 / 2 + 2 * (n : ℂ)‖ + ‖k‖ := by
        rw [show 1 / 2 - k + (2 * (n : ℂ) + 1) = (3 / 2 + 2 * (n : ℂ)) - k by ring]
        exact norm_sub_le _ _
      _ ≤ (3 / 2 + 2 * (n : ℝ)) + R := by
        have t1 := norm_add_le (3 / 2 : ℂ) (2 * (n : ℂ))
        have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
        have h2n : ‖2 * (n : ℂ)‖ = 2 * (n : ℝ) := by simp
        linarith
      _ ≤ (9 / 4 : ℝ) * ((n : ℝ) + 1) := by linarith
  have hden : (3 / 4 : ℝ) * ((n : ℝ) + 1) ≤ ‖k + (n : ℂ) + 1‖ := by
    have htri : ‖((n : ℂ) + 1)‖ ≤ ‖k + (n : ℂ) + 1‖ + ‖k‖ := by
      have hsub := norm_sub_le (k + (n : ℂ) + 1) k
      rwa [show k + (n : ℂ) + 1 - k = (n : ℂ) + 1 by ring] at hsub
    have hn1_norm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hn1_norm] at htri
    linarith
  have hfac : ‖((1 / 2 - k + (2 * (n : ℂ))) * (1 / 2 - k + (2 * (n : ℂ) + 1))) /
      (k + (n : ℂ) + 1) ^ 2‖ ≤ 9 := by
    rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (by positivity)]
    have hnum_sq : ‖1 / 2 - k + (2 * (n : ℂ))‖ * ‖1 / 2 - k + (2 * (n : ℂ) + 1)‖ ≤
        (81 / 16 : ℝ) * ((n : ℝ) + 1) ^ 2 := by
      calc
        ‖1 / 2 - k + (2 * (n : ℂ))‖ * ‖1 / 2 - k + (2 * (n : ℂ) + 1)‖
            ≤ ((9 / 4 : ℝ) * ((n : ℝ) + 1)) * ((9 / 4 : ℝ) * ((n : ℝ) + 1)) :=
          mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity)
        _ = (81 / 16 : ℝ) * ((n : ℝ) + 1) ^ 2 := by ring
    have hden_sq : (9 / 16 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ ‖k + (n : ℂ) + 1‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hden 2
      linarith [show ((3 / 4 : ℝ) * ((n : ℝ) + 1)) ^ 2 = (9 / 16 : ℝ) * ((n : ℝ) + 1) ^ 2 by ring]
    calc
      ‖1 / 2 - k + (2 * (n : ℂ))‖ * ‖1 / 2 - k + (2 * (n : ℂ) + 1)‖
          ≤ (81 / 16 : ℝ) * ((n : ℝ) + 1) ^ 2 := hnum_sq
      _ = 9 * ((9 / 16 : ℝ) * ((n : ℝ) + 1) ^ 2) := by ring
      _ ≤ 9 * ‖k + (n : ℂ) + 1‖ ^ 2 := by gcongr
  rw [hratio, norm_mul, mul_comm (9 : ℝ) _]
  exact mul_le_mul_of_nonneg_left hfac (norm_nonneg _)

private theorem gT_tail_le {J : ℕ} {R : ℝ} (hJ : 8 * R + 8 ≤ (J : ℝ))
    {k : ℂ} (hk_re : -(1 / 2 : ℝ) < k.re) (hk : ‖k‖ ≤ R) (d : ℕ) :
    ‖gT (J + d) k‖ ≤ ‖gT J k‖ * (9 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hJd : 8 * R + 8 ≤ ((J + d : ℕ) : ℝ) := by push_cast; linarith
    have hstep := gT_step_bound hk_re hk hJd
    rw [show J + (d + 1) = (J + d) + 1 by omega, pow_succ]
    calc
      ‖gT ((J + d) + 1) k‖ ≤ 9 * ‖gT (J + d) k‖ := hstep
      _ ≤ 9 * (‖gT J k‖ * (9 : ℝ) ^ d) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ‖gT J k‖ * ((9 : ℝ) ^ d * 9) := by ring

private theorem norm_gNCoeff_le (n : ℕ) : ‖gNCoeff n‖ ≤ (1 / 64 : ℝ) ^ n := by
  have hle : (Nat.centralBinom n : ℝ) ^ 3 ≤ (4 : ℝ) ^ (3 * n) := by
    calc
      (Nat.centralBinom n : ℝ) ^ 3 ≤ ((4 : ℝ) ^ n) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (centralBinom_le_pow4 n) 3
      _ = (4 : ℝ) ^ (3 * n) := by rw [← pow_mul]; ring_nf
  have hreal : (Nat.centralBinom n : ℝ) ^ 3 / (2 : ℝ) ^ (12 * n) ≤ (1 / 64 : ℝ) ^ n := by
    rw [div_le_iff₀ (by positivity)]
    calc
      (Nat.centralBinom n : ℝ) ^ 3 ≤ (4 : ℝ) ^ (3 * n) := hle
      _ = (2 : ℝ) ^ (6 * n) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; ring_nf
      _ = (1 / 64 : ℝ) ^ n * (2 : ℝ) ^ (12 * n) := by
        rw [show (2 : ℝ) ^ (12 * n) = ((2 : ℝ) ^ 12) ^ n by rw [← pow_mul], ← mul_pow,
          show (1 / 64 : ℝ) * (2 : ℝ) ^ 12 = (2 : ℝ) ^ 6 by norm_num, ← pow_mul]
  unfold gNCoeff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hreal

private theorem norm_gNCoeff_step_ratio (n : ℕ) :
    ‖gNCoeff (n + 1)‖ ≤ (1 / 64 : ℝ) * ‖gNCoeff n‖ := by
  have hpos : ∀ m : ℕ, 0 ≤ ((Nat.centralBinom m : ℝ) ^ 3 / (2 : ℝ) ^ (12 * m)) := fun _ => by positivity
  have h1 : (2 * (n : ℝ) + 1) ^ 3 / (512 * ((n : ℝ) + 1) ^ 3) ≤ 1 / 64 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hlt : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
    have hcub : (2 * (n : ℝ) + 1) ^ 3 ≤ 8 * ((n : ℝ) + 1) ^ 3 := by
      calc
        (2 * (n : ℝ) + 1) ^ 3 ≤ (2 * ((n : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) hlt 3
        _ = 8 * ((n : ℝ) + 1) ^ 3 := by ring
    linarith
  rw [gNCoeff_succ n, norm_mul]
  have hcast : ‖(2 * (n : ℂ) + 1) ^ 3 / (512 * ((n : ℂ) + 1) ^ 3)‖ =
      (2 * (n : ℝ) + 1) ^ 3 / (512 * ((n : ℝ) + 1) ^ 3) := by
    have hcoe : (2 * (n : ℂ) + 1) ^ 3 / (512 * ((n : ℂ) + 1) ^ 3) =
        (((2 * (n : ℝ) + 1) ^ 3 / (512 * ((n : ℝ) + 1) ^ 3) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcoe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hcast]
  calc
    ‖gNCoeff n‖ * ((2 * (n : ℝ) + 1) ^ 3 / (512 * ((n : ℝ) + 1) ^ 3))
        ≤ ‖gNCoeff n‖ * (1 / 64) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (1 / 64 : ℝ) * ‖gNCoeff n‖ := by ring

private theorem norm_gNCoeff_tail (J d : ℕ) :
    ‖gNCoeff (J + d)‖ ≤ ‖gNCoeff J‖ * (1 / 64 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show J + (d + 1) = (J + d) + 1 by omega, pow_succ]
    calc
      ‖gNCoeff ((J + d) + 1)‖ ≤ (1 / 64 : ℝ) * ‖gNCoeff (J + d)‖ := norm_gNCoeff_step_ratio _
      _ ≤ (1 / 64 : ℝ) * (‖gNCoeff J‖ * (1 / 64 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ‖gNCoeff J‖ * ((1 / 64 : ℝ) ^ d * (1 / 64 : ℝ)) := by ring

private theorem gG_ball_dom {k₀ : ℂ} (hk₀ : -(1 / 2 : ℝ) < k₀.re) :
    ∃ r > 0, Metric.ball k₀ r ⊆ {k : ℂ | -(1 / 2 : ℝ) < k.re} ∧
      ∃ C : ℝ, ∀ (n : ℕ), ∀ k ∈ Metric.ball k₀ r, ‖gG n k‖ ≤ C * (1 / 3 : ℝ) ^ n := by
  set r : ℝ := (k₀.re + 1 / 2) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hball_sub : Metric.ball k₀ r ⊆ {k : ℂ | -(1 / 2 : ℝ) < k.re} := by
    intro k hk
    have hkdist : ‖k - k₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hk
    have hre : -(r) < k.re - k₀.re := by
      have h1 : |k.re - k₀.re| ≤ ‖k - k₀‖ := Complex.abs_re_le_norm (k - k₀)
      have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hkdist)).1
      simpa using h2
    change -(1 / 2 : ℝ) < k.re
    dsimp [r] at hre
    linarith
  have hsub : Metric.closedBall k₀ r ⊆ {k : ℂ | -(1 / 2 : ℝ) < k.re} := by
    intro k hk
    have hkdist : ‖k - k₀‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hk
    have hre : -r ≤ k.re - k₀.re := by
      have h1 : |k.re - k₀.re| ≤ ‖k - k₀‖ := Complex.abs_re_le_norm (k - k₀)
      exact (abs_le.mp (le_trans h1 hkdist)).1
    change -(1 / 2 : ℝ) < k.re
    dsimp [r] at hre
    linarith
  set R : ℝ := r + ‖k₀‖
  set J : ℕ := Nat.ceil (8 * R + 8)
  have hJ : 8 * R + 8 ≤ (J : ℝ) := Nat.le_ceil _
  have hcomp : IsCompact (Metric.closedBall k₀ r) := isCompact_closedBall k₀ r
  have hne : (Metric.closedBall k₀ r).Nonempty := ⟨k₀, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨Mpref, hMpref⟩ := hcomp.exists_bound_of_continuousOn
    (differentiableOn_gPref.continuousOn.mono hsub)
  have hT_bound : ∃ MT : ℝ, 0 ≤ MT ∧ ∀ n ≤ J, ∀ k ∈ Metric.closedBall k₀ r, ‖gT n k‖ ≤ MT := by
    choose b hb using fun j : Fin (J + 1) =>
      hcomp.exists_bound_of_continuousOn ((continuousOn_gT j.1).mono hsub)
    refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty (fun j => max (b j) 0)),
      by positivity, fun n hn k hk => ?_⟩
    have hj : ‖gT n k‖ ≤ b ⟨n, Nat.lt_succ_of_le hn⟩ := hb ⟨n, Nat.lt_succ_of_le hn⟩ k hk
    have hle : b ⟨n, Nat.lt_succ_of_le hn⟩ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j => max (b j) 0) :=
      le_trans (le_max_left _ _)
        (Finset.le_sup' (fun j : Fin (J + 1) => max (b j) 0) (Finset.mem_univ _))
    exact hj.trans (hle.trans (le_max_right _ _))
  rcases hT_bound with ⟨MT, hMT_nonneg, hMT⟩
  have hMTJ : ∀ k ∈ Metric.closedBall k₀ r, ‖gT J k‖ ≤ MT := hMT J le_rfl
  set C : ℝ := ‖(1 / (Real.pi : ℂ))‖ * 1200 * (1 + R) * max Mpref 0 * MT * (64 / 9 : ℝ) ^ J
  refine ⟨r, hr, hball_sub, C, fun n k hk_ball => ?_⟩
  have hk_cb : k ∈ Metric.closedBall k₀ r := Metric.ball_subset_closedBall hk_ball
  have hk_re : -(1 / 2 : ℝ) < k.re := hsub hk_cb
  have hk_norm : ‖k‖ ≤ R := by
    have hdist : ‖k - k₀‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hk_cb
    calc
      ‖k‖ = ‖(k - k₀) + k₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖k - k₀‖ + ‖k₀‖ := norm_add_le _ _
      _ ≤ r + ‖k₀‖ := add_le_add hdist le_rfl
      _ = R := by ring
  have hPref_bd : ‖gPref k‖ ≤ max Mpref 0 := (hMpref k hk_cb).trans (le_max_left _ _)
  have hP_bd : ‖gP n k‖ ≤ 300 * ((n : ℝ) + 1) ^ 2 * (1 + R) :=
    (norm_gP_le n k).trans (by gcongr)
  have hTG : ‖gNCoeff n‖ * ‖gT n k‖ ≤ MT * (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ n := by
    by_cases hle : n ≤ J
    · have ht := hMT n hle k hk_cb
      have hc := norm_gNCoeff_le n
      have hrate : (1 / 64 : ℝ) ^ n ≤ (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ n := by
        have hp : (1 / 64 : ℝ) ^ n ≤ (9 / 64 : ℝ) ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have hj1 : (1 : ℝ) ≤ (64 / 9 : ℝ) ^ J := one_le_pow₀ (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 64) n]
      calc
        ‖gNCoeff n‖ * ‖gT n k‖ ≤ (1 / 64 : ℝ) ^ n * MT :=
          mul_le_mul hc ht (norm_nonneg _) (by positivity)
        _ = MT * (1 / 64 : ℝ) ^ n := by ring
        _ ≤ MT * ((64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hrate hMT_nonneg
        _ = MT * (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ n := by ring
    · have hn_ge : J ≤ n := Nat.le_of_not_ge hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn_ge
      subst hd
      have hnc := (norm_gNCoeff_tail J d).trans
        (mul_le_mul_of_nonneg_right (norm_gNCoeff_le J) (by positivity))
      have ht := (gT_tail_le hJ hk_re hk_norm d).trans
        (mul_le_mul_of_nonneg_right (hMTJ k hk_cb) (by positivity))
      have hstep : (1 / 64 : ℝ) ^ J * ((1 / 64 : ℝ) ^ d * (9 : ℝ) ^ d) ≤
          (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ (J + d) := by
        have hinv : (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ (J + d) = (9 / 64 : ℝ) ^ d := by
          rw [pow_add, ← mul_assoc, ← mul_pow,
            show (64 / 9 : ℝ) * (9 / 64) = 1 by norm_num, one_pow, one_mul]
        rw [hinv, ← mul_pow, show (1 / 64 : ℝ) * 9 = (9 / 64 : ℝ) by norm_num]
        have h164 : (1 / 64 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 64) d]
      calc
        ‖gNCoeff (J + d)‖ * ‖gT (J + d) k‖
            ≤ ((1 / 64 : ℝ) ^ J * (1 / 64 : ℝ) ^ d) * (MT * (9 : ℝ) ^ d) :=
          mul_le_mul hnc ht (norm_nonneg _) (by positivity)
        _ = MT * ((1 / 64 : ℝ) ^ J * ((1 / 64 : ℝ) ^ d * (9 : ℝ) ^ d)) := by ring
        _ ≤ MT * ((64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ (J + d)) :=
          mul_le_mul_of_nonneg_left hstep hMT_nonneg
        _ = MT * (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ (J + d) := by ring
  unfold gG
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc
    ‖(1 / (Real.pi : ℂ))‖ * ‖gP n k‖ * ‖gNCoeff n‖ * ‖gPref k‖ * ‖gT n k‖
        = ‖(1 / (Real.pi : ℂ))‖ * ‖gP n k‖ * ‖gPref k‖ * (‖gNCoeff n‖ * ‖gT n k‖) := by ring
    _ ≤ ‖(1 / (Real.pi : ℂ))‖ * (300 * ((n : ℝ) + 1) ^ 2 * (1 + R)) * max Mpref 0 *
          (MT * (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ n) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hP_bd (norm_nonneg _))
          hPref_bd (norm_nonneg _) (by positivity)) hTG (by positivity) (by positivity)
    _ ≤ ‖(1 / (Real.pi : ℂ))‖ * (300 * (4 * (2 : ℝ) ^ n) * (1 + R)) * max Mpref 0 *
          (MT * (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ n) := by
        gcongr; exact succ_sq_le_4_pow2 n
    _ = C * ((9 / 64 : ℝ) * 2) ^ n := by
        dsimp [C]; rw [mul_pow]; ring
    _ ≤ C * (1 / 3 : ℝ) ^ n := by
        have hC_nn : 0 ≤ C := by dsimp [C]; positivity
        have hrw : (9 / 64 : ℝ) * 2 ≤ 1 / 3 := by norm_num
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrw n) hC_nn


theorem summable_gG {k : ℂ} (hk : -(1 / 2 : ℝ) < k.re) :
    Summable (fun n : ℕ => gG n k) := by
  obtain ⟨r, hr, _, C, hbd⟩ := gG_ball_dom hk
  have hk_ball : k ∈ Metric.ball k r := Metric.mem_ball_self hr
  have hgeom : Summable (fun n : ℕ => C * (1 / 3 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  exact Summable.of_norm_bounded hgeom (fun n => hbd n k hk_ball)

theorem differentiableOn_gSum :
    DifferentiableOn ℂ gSum {k : ℂ | -(1 / 2 : ℝ) < k.re} := by
  intro k₀ hk₀
  obtain ⟨r, hr, hsub, C, hbd⟩ := gG_ball_dom hk₀
  have hgeom : Summable (fun n : ℕ => C * (1 / 3 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hdiff_ball : DifferentiableOn ℂ gSum (Metric.ball k₀ r) := by
    unfold gSum
    exact differentiableOn_tsum_of_summable_norm hgeom
      (fun n => (differentiableOn_gG n).mono hsub) isOpen_ball hbd
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds k₀ hr)).differentiableWithinAt

private theorem tendsto_gF_zero {k : ℂ} (hk : -(1 / 2 : ℝ) < k.re) :
    Tendsto (fun n : ℕ => gF n k) atTop (𝓝 (0 : ℂ)) := by
  set R : ℝ := ‖k‖
  set J : ℕ := Nat.ceil (8 * R + 8)
  have hJ : 8 * R + 8 ≤ (J : ℝ) := Nat.le_ceil _
  set C₀ : ℝ :=
      ‖(1 / (Real.pi : ℂ))‖ * 256 * 8 * ‖gPref k‖ * ‖gNCoeff J‖ * ‖gT J k‖ * (64 / 9 : ℝ) ^ J
  have htend_geom : Tendsto (fun n : ℕ => C₀ * (1 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)
    simpa only [mul_zero] using h0.const_mul C₀
  have hbound : ∀ᶠ n : ℕ in atTop, ‖gF n k‖ ≤ C₀ * (1 / 3 : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop (J + 1)] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm_ge : J ≤ m + 1 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_ge
    have hnc := norm_gNCoeff_tail J d
    have ht := gT_tail_le hJ hk (le_rfl : ‖k‖ ≤ R) d
    rw [← hd] at hnc ht
    have hT_eq : gT (m + 1) k =
        (cPoch (1 / 2 - k) (2 * m + 1) / (cPoch (k + 1) (m + 1)) ^ 2) *
          (2 * ((m + 1 : ℕ) : ℂ) - 1 / 2 - k) := by
      unfold gT
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, cPoch_succ]
      push_cast
      have hsub_eq : (1 / 2 - k + (2 * (m : ℂ) + 1)) = 2 * ((m : ℂ) + 1) - 1 / 2 - k := by ring
      rw [hsub_eq]
      ring
    have hF_rel : gF (m + 1) k * (2 * ((m + 1 : ℕ) : ℂ) - 1 / 2 - k) =
        (1 / (Real.pi : ℂ)) * (256 * ((m + 1 : ℕ) : ℂ) ^ 3) * gNCoeff (m + 1) * gPref k *
          gT (m + 1) k := by
      rw [gF_succ m k, hT_eq]
      ring
    have hden_lb : (1 : ℝ) ≤ ‖2 * ((m + 1 : ℕ) : ℂ) - 1 / 2 - k‖ := by
      have htri2 := norm_add_le (2 * ((m + 1 : ℕ) : ℂ) - 1 / 2 - k) k
      have heq : (2 * ((m + 1 : ℕ) : ℂ) - 1 / 2 - k) + k = 2 * ((m + 1 : ℕ) : ℂ) - 1 / 2 := by ring
      rw [heq] at htri2
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmain : ‖2 * ((m + 1 : ℕ) : ℂ) - 1 / 2‖ = 2 * ((m : ℝ) + 1) - 1 / 2 := by
        have hcoe : 2 * ((m + 1 : ℕ) : ℂ) - 1 / 2 =
            (((2 * ((m : ℝ) + 1) - 1 / 2 : ℝ)) : ℂ) := by push_cast; ring
        rw [hcoe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hJ_le : 8 * R + 8 ≤ ((m : ℝ) + 1) := by
        have := hJ.trans (by exact_mod_cast hm_ge : (J : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        simpa [Nat.cast_add, Nat.cast_one] using this
      rw [hmain] at htri2
      linarith [norm_nonneg k]
    have hm1_cube : ‖((m + 1 : ℕ) : ℂ) ^ 3‖ ≤ 8 * (2 : ℝ) ^ (m + 1) := by
      have hcoe : ‖((m + 1 : ℕ) : ℂ) ^ 3‖ = ((m : ℝ) + 1) ^ 3 := by
        have h1 : (((m + 1 : ℕ) : ℂ) ^ 3) = ((((m : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hcoe]
      have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
      have hm_cub := succ_cube_le_8_pow2 m
      linarith
    have hnormF_le : ‖gF (m + 1) k‖ ≤
        ‖(1 / (Real.pi : ℂ)) * (256 * ((m + 1 : ℕ) : ℂ) ^ 3) * gNCoeff (m + 1) * gPref k *
          gT (m + 1) k‖ := by
      have hm1 := congrArg norm hF_rel
      rw [norm_mul] at hm1
      calc
        ‖gF (m + 1) k‖ = ‖gF (m + 1) k‖ * 1 := (mul_one _).symm
        _ ≤ ‖gF (m + 1) k‖ * ‖2 * ((m + 1 : ℕ) : ℂ) - 1 / 2 - k‖ :=
          mul_le_mul_of_nonneg_left hden_lb (norm_nonneg _)
        _ = ‖(1 / (Real.pi : ℂ)) * (256 * ((m + 1 : ℕ) : ℂ) ^ 3) * gNCoeff (m + 1) * gPref k *
              gT (m + 1) k‖ := hm1
    have hstep_rate : (1 / 64 : ℝ) ^ d * (9 : ℝ) ^ d =
        (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ (m + 1) := by
      have h1 : (1 / 64 : ℝ) ^ d * (9 : ℝ) ^ d = (9 / 64 : ℝ) ^ d := by
        rw [← mul_pow]; norm_num
      have h2 : (64 / 9 : ℝ) ^ J * (9 / 64 : ℝ) ^ (m + 1) = (9 / 64 : ℝ) ^ d := by
        rw [hd, pow_add, ← mul_assoc, ← mul_pow,
          show (64 / 9 : ℝ) * (9 / 64) = 1 by norm_num, one_pow, one_mul]
      exact h1.trans h2.symm
    calc
      ‖gF (m + 1) k‖
          ≤ ‖(1 / (Real.pi : ℂ))‖ * (256 * ‖((m + 1 : ℕ) : ℂ) ^ 3‖) * ‖gNCoeff (m + 1)‖ *
              ‖gPref k‖ * ‖gT (m + 1) k‖ := by
            refine hnormF_le.trans_eq ?_
            simp
      _ ≤ ‖(1 / (Real.pi : ℂ))‖ * (256 * (8 * (2 : ℝ) ^ (m + 1))) * (‖gNCoeff J‖ * (1 / 64 : ℝ) ^ d) *
            ‖gPref k‖ * (‖gT J k‖ * (9 : ℝ) ^ d) := by
          gcongr
      _ = (‖(1 / (Real.pi : ℂ))‖ * 256 * 8 * ‖gPref k‖ * ‖gNCoeff J‖ * ‖gT J k‖) *
            (2 : ℝ) ^ (m + 1) * ((1 / 64 : ℝ) ^ d * (9 : ℝ) ^ d) := by ring
      _ = C₀ * ((9 / 64 : ℝ) * 2) ^ (m + 1) := by
          rw [hstep_rate, mul_pow]
          dsimp [C₀]
          ring
      _ ≤ C₀ * (1 / 3 : ℝ) ^ (m + 1) := by
          have hC0 : 0 ≤ C₀ := by dsimp [C₀]; positivity
          have hrw : (9 / 64 : ℝ) * 2 ≤ 1 / 3 := by norm_num
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrw (m + 1)) hC0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound htend_geom


/-- `1`-periodicity of `gSum` on `{k : ℂ | -(1 / 2 : ℝ) < k.re}`. -/
theorem gSum_add_one {k : ℂ} (hk : -(1 / 2 : ℝ) < k.re) :
    gSum (k + 1) = gSum k := by
  have hk1 : -(1 / 2 : ℝ) < (k + 1).re := by simp; linarith
  have hs1 := (summable_gG hk1).hasSum
  have hs0 := (summable_gG hk).hasSum
  have hdiff : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (gG n (k + 1) - gG n k))
      atTop (𝓝 (gSum (k + 1) - gSum k)) := by
    have hsub := hs1.sub hs0
    simpa only [gSum] using hsub.tendsto_sum_nat
  have hF_tel : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (gG n (k + 1) - gG n k)) = gF N k := by
    intro N
    induction N with
    | zero => simp [gF]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← g_wz_eq N hk]
      ring
  have hlim0 := tendsto_gF_zero hk
  have hF_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (gG n (k + 1) - gG n k))
      atTop (𝓝 (0 : ℂ)) := hlim0.congr (fun N => (hF_tel N).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hF_lim)

/-! ## Section 6: Beta-Integral Prefactor Bound & Vertical Strip Estimate (`0 ≤ k.re ≤ 1`) -/

/-- **Beta-integral prefactor bound** (zero Stirling needed):
for `0 < s < 1` and `0 ≤ k.re`, `‖Γ(k + s) / (Γ(s) Γ(k + 1))‖ ≤ 1`. -/
theorem norm_Gamma_div_Gamma_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℂ} (hk : 0 ≤ k.re) :
    ‖Complex.Gamma (k + (s : ℂ)) / (Complex.Gamma (s : ℂ) * Complex.Gamma (k + 1))‖ ≤ 1 := by
  have hks_re : 0 < (k + (s : ℂ)).re := by simp; linarith
  have h1s_re : 0 < ((1 - s : ℝ) : ℂ).re := by simp; linarith
  have hs_re : 0 < (s : ℂ).re := by simp [hs0]
  have hsum : (k + (s : ℂ)) + ((1 - s : ℝ) : ℂ) = k + 1 := by push_cast; ring
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (k + (s : ℂ)) ((1 - s : ℝ) : ℂ) hks_re h1s_re
  rw [hsum] at hbeta
  have hbeta_s := Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) ((1 - s : ℝ) : ℂ) hs_re h1s_re
  have hsum_s : (s : ℂ) + ((1 - s : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [hsum_s, Complex.Gamma_one, div_one] at hbeta_s
  have hg_s_ne : Complex.Gamma (s : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_re
  have hg_1s_ne : Complex.Gamma ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1s_re
  have hfrac : Complex.Gamma (k + (s : ℂ)) / (Complex.Gamma (s : ℂ) * Complex.Gamma (k + 1)) =
      Complex.betaIntegral (k + (s : ℂ)) ((1 - s : ℝ) : ℂ) /
        (Complex.Gamma (s : ℂ) * Complex.Gamma ((1 - s : ℝ) : ℂ)) := by
    have hmul : Complex.Gamma (k + (s : ℂ)) * Complex.Gamma ((1 - s : ℝ) : ℂ) /
        Complex.Gamma (k + 1) = Complex.betaIntegral (k + (s : ℂ)) ((1 - s : ℝ) : ℂ) := hbeta.symm
    have hgk1 : Complex.Gamma (k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [← hmul]
    field_simp
  rw [hfrac, norm_div]
  have hint_s : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1))
      MeasureTheory.volume 0 1 :=
    Complex.betaIntegral_convergent hs_re h1s_re
  have hnorm_beta :
      ‖Complex.betaIntegral (k + (s : ℂ)) ((1 - s : ℝ) : ℂ)‖ ≤
        ‖Complex.Gamma (s : ℂ) * Complex.Gamma ((1 - s : ℝ) : ℂ)‖ := by
    have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ‖(x : ℂ) ^ (k + (s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ ≤
          ‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x ≤ 1 := hx.2
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      refine Real.rpow_le_rpow_of_exponent_ge hx0 hx1 ?_
      simp [hk]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall hpt) hint_s.norm
    have heq_pos : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ((‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ : ℝ) : ℂ) =
          (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have hsub_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have h1 : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hx0.le]; push_cast; rfl
      have h2 : (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1) = (((1 - x) ^ (-s) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hsub_nn]
        push_cast; ring_nf
      rw [h1, h2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hsub_nn _))]
    have hint_eq :
        ∫ x : ℝ in (0 : ℝ)..1,
          ((‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ : ℝ) : ℂ) =
          Complex.betaIntegral (s : ℂ) ((1 - s : ℝ) : ℂ) := by
      unfold Complex.betaIntegral
      exact intervalIntegral.integral_congr_ae
        (MeasureTheory.ae_of_all _ fun x hx => by
          rw [Set.uIoc_of_le zero_le_one] at hx
          exact heq_pos x hx)
    have hre_int :
        ((∫ x : ℝ in (0 : ℝ)..1,
            ‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ : ℝ) : ℂ) =
          Complex.betaIntegral (s : ℂ) ((1 - s : ℝ) : ℂ) := by
      rw [← hint_eq]
      exact (Complex.ofRealCLM.intervalIntegral_comp_comm hint_s.norm).symm
    have hnorm_rhs :
        ‖Complex.betaIntegral (s : ℂ) ((1 - s : ℝ) : ℂ)‖ =
          ∫ x : ℝ in (0 : ℝ)..1,
            ‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ := by
      rw [← hre_int, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _)]
    calc
      ‖Complex.betaIntegral (k + (s : ℂ)) ((1 - s : ℝ) : ℂ)‖ ≤
          ∫ x : ℝ in (0 : ℝ)..1,
            ‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ := hle_int
      _ = ‖Complex.betaIntegral (s : ℂ) ((1 - s : ℝ) : ℂ)‖ := hnorm_rhs.symm
      _ = ‖Complex.Gamma (s : ℂ) * Complex.Gamma ((1 - s : ℝ) : ℂ)‖ := by rw [hbeta_s]
  rw [div_le_one (norm_pos_iff.mpr (mul_ne_zero hg_s_ne hg_1s_ne))]
  exact hnorm_beta

theorem norm_gPref_le_pi {k : ℂ} (hk : 0 ≤ k.re) : ‖gPref k‖ ≤ Real.pi := by
  have hb := norm_Gamma_div_Gamma_le_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hk
  have hg12_sq : ‖Complex.Gamma ((1 / 2 : ℝ) : ℂ)‖ ^ 2 = Real.pi := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      Real.Gamma_one_half_eq, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt Real.pi_pos.le]
  have hg12_ne : Complex.Gamma ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hgk1_ne : Complex.Gamma (k + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have heq : Complex.Gamma (k + 1 / 2) / Complex.Gamma (k + 1) =
      Complex.Gamma ((1 / 2 : ℝ) : ℂ) *
        (Complex.Gamma (k + ((1 / 2 : ℝ) : ℂ)) /
          (Complex.Gamma ((1 / 2 : ℝ) : ℂ) * Complex.Gamma (k + 1))) := by
    rw [show k + ((1 / 2 : ℝ) : ℂ) = k + 1 / 2 by push_cast; ring]
    field_simp
  unfold gPref
  rw [norm_pow, heq, norm_mul, mul_pow, hg12_sq]
  calc
    Real.pi * ‖Complex.Gamma (k + ((1 / 2 : ℝ) : ℂ)) /
        (Complex.Gamma ((1 / 2 : ℝ) : ℂ) * Complex.Gamma (k + 1))‖ ^ 2
        ≤ Real.pi * 1 ^ 2 := by gcongr
    _ = Real.pi := by ring

private theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 a (Finset.mem_insert_self a s)) (h1 a (Finset.mem_insert_self a s)))

private theorem sum_Ico_telescope (k₀ n : ℕ) (hk₀ : 1 ≤ k₀) :
    ∑ j ∈ Finset.Ico k₀ n, ((1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1)) ≤ 1 / (k₀ : ℝ) := by
  induction n with
  | zero =>
    rw [Finset.Ico_eq_empty_of_le (Nat.zero_le k₀), Finset.sum_empty]
    positivity
  | succ n _ =>
    by_cases hkn : k₀ ≤ n
    · have hexact : ∀ m ≥ k₀,
          ∑ j ∈ Finset.Ico k₀ m, ((1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1)) =
            1 / (k₀ : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases hkm : k₀ ≤ m
          · rw [Finset.sum_Ico_succ_top hkm, ihm hkm]
            push_cast
            ring
          · have hmeq : m + 1 = k₀ := by omega
            rw [hmeq, Finset.Ico_self, Finset.sum_empty]
            ring
      rw [hexact (n + 1) (by omega)]
      have hn1 : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      positivity

private theorem tail_prod_one_add_le_exp {k₀ n : ℕ} (hk₀ : 1 ≤ k₀) (y : ℝ) :
    ∏ j ∈ Finset.Ico k₀ n, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp (y ^ 2 / (k₀ : ℝ)) := by
  have hterm : ∀ j ∈ Finset.Ico k₀ n,
      1 + y ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ Real.exp (y ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) := by
    intro j hj
    have hj_ge : 1 ≤ j := le_trans hk₀ (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_ge
    have hdiv : y ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ y ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
      have hid : (1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
        field_simp; ring
      rw [hid, mul_one_div]
      refine div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) ?_
      nlinarith
    exact (Real.add_one_le_exp _).trans' (by linarith) |>.trans (Real.exp_le_exp.mpr hdiv)
  calc
    ∏ j ∈ Finset.Ico k₀ n, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2)
        ≤ ∏ j ∈ Finset.Ico k₀ n, Real.exp (y ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) :=
      finset_prod_le_prod (Finset.Ico k₀ n) (fun _ _ => by positivity) hterm
    _ = Real.exp (∑ j ∈ Finset.Ico k₀ n, y ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) :=
      (Real.exp_sum _ _).symm
    _ = Real.exp (y ^ 2 * ∑ j ∈ Finset.Ico k₀ n, (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (y ^ 2 * (1 / (k₀ : ℝ))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_Ico_telescope k₀ n hk₀) (sq_nonneg y))
    _ = Real.exp (y ^ 2 / (k₀ : ℝ)) := by ring_nf

private theorem prod_range_add_one_eq_factorial (r : ℕ) :
    ∏ j ∈ Finset.range r, ((j : ℝ) + 1) = (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private theorem prod_one_add_sq_div_sq_le_exp (n : ℕ) (y : ℝ) :
    ∏ j ∈ Finset.range n, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) ≤
      5 * Real.exp 4 * Real.exp (4.5 * |y|) := by
  set z : ℝ := |y|
  have hz_nn : 0 ≤ z := abs_nonneg y
  have hsq : y ^ 2 = z ^ 2 := (sq_abs y).symm
  rw [hsq]
  by_cases hz2 : z ≤ 2
  · have hz4 : z ^ 2 ≤ 4 := by nlinarith
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      have h1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.exp (4.5 * z) := Real.one_le_exp (by positivity)
      nlinarith
    | succ m =>
      have hsplit : ∏ j ∈ Finset.range (m + 1), (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) =
          (1 + z ^ 2) * ∏ j ∈ Finset.Ico 1 (m + 1), (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) := by
        rw [← Finset.prod_range_mul_prod_Ico _ (by omega : 1 ≤ m + 1)]
        simp [Finset.range_one]
      rw [hsplit]
      have h0 : 1 + z ^ 2 ≤ 5 := by linarith
      have htail : ∏ j ∈ Finset.Ico 1 (m + 1), (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp 4 := by
        refine (tail_prod_one_add_le_exp le_rfl z).trans ?_
        exact Real.exp_le_exp.mpr (by simpa using hz4)
      have h2 : (1 : ℝ) ≤ Real.exp (4.5 * z) := Real.one_le_exp (by positivity)
      calc
        (1 + z ^ 2) * ∏ j ∈ Finset.Ico 1 (m + 1), (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2)
            ≤ 5 * Real.exp 4 := mul_le_mul h0 htail (by positivity) (by norm_num)
        _ ≤ 5 * Real.exp 4 * Real.exp (4.5 * z) := by nlinarith [Real.exp_pos (4 : ℝ)]
  · push Not at hz2
    set m : ℕ := Nat.floor z
    have hm2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hm_le : (m : ℝ) ≤ z := Nat.floor_le hz_nn
    have hz_lt : z < (m : ℝ) + 1 := Nat.lt_floor_add_one z
    set r : ℕ := min n m
    have hrn : r ≤ n := min_le_left n m
    have hrm : r ≤ m := min_le_right n m
    have hr_le_z : (r : ℝ) ≤ z := le_trans (by exact_mod_cast hrm) hm_le
    rw [← Finset.prod_range_mul_prod_Ico _ hrn]
    have hhead : ∏ j ∈ Finset.range r, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp (3 * z) := by
      have hle_each : ∀ j ∈ Finset.range r,
          1 + z ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 2 * (z ^ 2 / ((j : ℝ) + 1) ^ 2) := by
        intro j hj
        have hjr : j + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hj1 : (j : ℝ) + 1 ≤ z := le_trans (by exact_mod_cast hjr) hr_le_z
        have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have h1_le : 1 ≤ z ^ 2 / ((j : ℝ) + 1) ^ 2 := by
          rw [one_le_div (by positivity)]; nlinarith
        linarith
      have hprod_le := finset_prod_le_prod (Finset.range r) (fun _ _ => by positivity) hle_each
      have hprod_eq :
          ∏ j ∈ Finset.range r, (2 * (z ^ 2 / ((j : ℝ) + 1) ^ 2)) =
            (2 : ℝ) ^ r * (z ^ r / (r.factorial : ℝ)) ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_div_distrib,
          Finset.prod_const, Finset.card_range, Finset.prod_pow, prod_range_add_one_eq_factorial,
          ← pow_mul, mul_comm 2 r, pow_mul, div_pow]
      have h2r : (2 : ℝ) ^ r ≤ Real.exp z := by
        have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc
          (2 : ℝ) ^ r ≤ (Real.exp 1) ^ r := pow_le_pow_left₀ (by norm_num) h2_exp r
          _ = Real.exp (r : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
          _ ≤ Real.exp z := Real.exp_le_exp.mpr hr_le_z
      have hz_fac : (z ^ r / (r.factorial : ℝ)) ^ 2 ≤ Real.exp (2 * z) := by
        have hp : z ^ r / (r.factorial : ℝ) ≤ Real.exp z :=
          (Finset.single_le_sum (f := fun i : ℕ => z ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))).trans
            (Real.sum_le_exp_of_nonneg hz_nn (r + 1))
        calc
          (z ^ r / (r.factorial : ℝ)) ^ 2 ≤ (Real.exp z) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hp 2
          _ = Real.exp (2 * z) := by rw [← Real.exp_natCast_mul]; push_cast; ring
      calc
        ∏ j ∈ Finset.range r, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2)
            ≤ (2 : ℝ) ^ r * (z ^ r / (r.factorial : ℝ)) ^ 2 := hprod_le.trans_eq hprod_eq
        _ ≤ Real.exp z * Real.exp (2 * z) := mul_le_mul h2r hz_fac (by positivity) (by positivity)
        _ = Real.exp (3 * z) := by rw [← Real.exp_add]; ring_nf
    have htail : ∏ j ∈ Finset.Ico r n, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp (1.5 * z) := by
      by_cases hnm : n ≤ m
      · dsimp [r]; rw [min_eq_left hnm, Finset.Ico_self, Finset.prod_empty]
        exact Real.one_le_exp (by positivity)
      · have hmn : m < n := Nat.lt_of_not_ge hnm
        dsimp [r]; rw [min_eq_right hmn.le]
        refine (tail_prod_one_add_le_exp (by omega : 1 ≤ m) z).trans ?_
        refine Real.exp_le_exp.mpr ?_
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        rw [div_le_iff₀ hm_pos]
        have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        nlinarith
    have h5e4 : (1 : ℝ) ≤ 5 * Real.exp 4 := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    calc
      (∏ j ∈ Finset.range r, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2)) *
          (∏ j ∈ Finset.Ico r n, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2))
          ≤ Real.exp (3 * z) * Real.exp (1.5 * z) :=
        mul_le_mul hhead htail (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = Real.exp (4.5 * z) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 5 * Real.exp 4 * Real.exp (4.5 * z) := by nlinarith [Real.exp_pos (4.5 * z)]

private theorem norm_sq_cPoch_half_sub_div_fac {k : ℂ} (hk0 : 0 ≤ k.re) (hk1 : k.re ≤ 1)
    (m : ℕ) :
    ‖cPoch (1 / 2 - k) m / (m.factorial : ℂ)‖ ^ 2 ≤
      ∏ j ∈ Finset.range m, (1 + k.im ^ 2 / ((j : ℝ) + 1) ^ 2) := by
  induction m with
  | zero => simp [cPoch]
  | succ m ih =>
    have hstep : ‖(1 / 2 - k + (m : ℂ)) / ((m : ℂ) + 1)‖ ^ 2 ≤
        1 + k.im ^ 2 / ((m : ℝ) + 1) ^ 2 := by
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hnum : ‖1 / 2 - k + (m : ℂ)‖ ^ 2 = (1 / 2 - k.re + (m : ℝ)) ^ 2 + k.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
      have hre_sq : (1 / 2 - k.re + (m : ℝ)) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      have hden : ‖(m : ℂ) + 1‖ ^ 2 = ((m : ℝ) + 1) ^ 2 := by
        rw [show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [norm_div, div_pow, hnum, hden, div_le_iff₀ (by positivity)]
      calc
        (1 / 2 - k.re + (m : ℝ)) ^ 2 + k.im ^ 2 ≤ ((m : ℝ) + 1) ^ 2 + k.im ^ 2 := by linarith
        _ = (1 + k.im ^ 2 / ((m : ℝ) + 1) ^ 2) * ((m : ℝ) + 1) ^ 2 := by field_simp
    rw [cPoch_succ, Finset.prod_range_succ]
    have hfac_eq : cPoch (1 / 2 - k) m * (1 / 2 - k + (m : ℂ)) /
        (((m + 1).factorial : ℕ) : ℂ) =
        (cPoch (1 / 2 - k) m / (m.factorial : ℂ)) * ((1 / 2 - k + (m : ℂ)) / ((m : ℂ) + 1)) := by
      rw [Nat.factorial_succ]
      push_cast
      have hm : (m.factorial : ℂ) ≠ 0 := by positivity
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by
        intro h; have hre := congrArg Complex.re h
        simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
      field_simp
    rw [hfac_eq, norm_mul, mul_pow]
    exact mul_le_mul ih hstep (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)

private theorem factorial_le_norm_cPoch_add_one {k : ℂ} (hk0 : 0 ≤ k.re) (n : ℕ) :
    (n.factorial : ℝ) ≤ ‖cPoch (k + 1) n‖ := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    have hstep : ((n : ℝ) + 1) ≤ ‖k + 1 + (n : ℂ)‖ := by
      have hre : ((n : ℝ) + 1) ≤ (k + 1 + (n : ℂ)).re := by simp; linarith
      exact hre.trans (Complex.re_le_norm _)
    rw [Nat.factorial_succ, cPoch_succ, norm_mul]
    push_cast
    rw [mul_comm ((n : ℝ) + 1) _]
    exact mul_le_mul ih hstep (by positivity) (norm_nonneg _)

/-- Vertical-strip bound `‖gSum k‖ ≤ C * exp (3 * |k.im|)` on `0 ≤ k.re ≤ 1` (`3 < 2 * π`). -/
theorem norm_gSum_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℂ, 0 ≤ k.re → k.re ≤ 1 → ‖gSum k‖ ≤ C * Real.exp (3 * |k.im|) := by
  set A : ℝ := Real.sqrt (5 * Real.exp 4)
  set C_strip : ℝ := (4 / 3 : ℝ) * (6000 * A)
  refine ⟨C_strip, by positivity, fun k hk0 hk1 => ?_⟩
  have hk_gt : -(1 / 2 : ℝ) < k.re := by linarith
  have hsum := summable_gG hk_gt
  have hpref := norm_gPref_le_pi hk0
  have hnorm_fac_sq : ∀ n : ℕ,
      ‖cPoch (1 / 2 - k) (2 * n)‖ ≤ ((2 * n).factorial : ℝ) * A * Real.exp (2.25 * |k.im|) := by
    intro n
    have hsq := (norm_sq_cPoch_half_sub_div_fac hk0 hk1 (2 * n)).trans
      (prod_one_add_sq_div_sq_le_exp (2 * n) k.im)
    have hfac_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
    have hdiv_norm : ‖cPoch (1 / 2 - k) (2 * n) / (((2 * n).factorial : ℕ) : ℂ)‖ =
        ‖cPoch (1 / 2 - k) (2 * n)‖ / ((2 * n).factorial : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
    rw [hdiv_norm] at hsq
    have hsqrt : ‖cPoch (1 / 2 - k) (2 * n)‖ / ((2 * n).factorial : ℝ) ≤
        Real.sqrt (5 * Real.exp 4 * Real.exp (4.5 * |k.im|)) :=
      Real.le_sqrt_of_sq_le hsq
    have hexp_sqrt : Real.sqrt (5 * Real.exp 4 * Real.exp (4.5 * |k.im|)) =
        A * Real.exp (2.25 * |k.im|) := by
      rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
      congr 1
      ring_nf
    rw [hexp_sqrt, div_le_iff₀ hfac_pos] at hsqrt
    linarith [show (A * Real.exp (2.25 * |k.im|)) * ((2 * n).factorial : ℝ) =
        ((2 * n).factorial : ℝ) * A * Real.exp (2.25 * |k.im|) by ring]
  have hterm : ∀ n : ℕ, ‖gG n k‖ ≤ (6000 * A * Real.exp (3 * |k.im|)) * (1 / 4 : ℝ) ^ n := by
    intro n
    have hB_ge := factorial_le_norm_cPoch_add_one hk0 n
    have hB_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hT_bd : ‖gT n k‖ ≤ (Nat.centralBinom n : ℝ) * A * Real.exp (2.25 * |k.im|) := by
      unfold gT
      rw [norm_div, norm_pow, div_le_iff₀ (by
        have : 0 < ‖cPoch (k + 1) n‖ := lt_of_lt_of_le hB_pos hB_ge
        positivity)]
      have hcb := (centralBinom_mul_fac_sq n).symm
      have hcb_r : ((2 * n).factorial : ℝ) =
          (Nat.centralBinom n : ℝ) * ((n.factorial : ℝ) ^ 2) := by
        exact_mod_cast hcb.trans (by ring)
      calc
        ‖cPoch (1 / 2 - k) (2 * n)‖
            ≤ ((2 * n).factorial : ℝ) * A * Real.exp (2.25 * |k.im|) := hnorm_fac_sq n
        _ = ((Nat.centralBinom n : ℝ) * A * Real.exp (2.25 * |k.im|)) * (n.factorial : ℝ) ^ 2 := by
          rw [hcb_r]; ring
        _ ≤ ((Nat.centralBinom n : ℝ) * A * Real.exp (2.25 * |k.im|)) * ‖cPoch (k + 1) n‖ ^ 2 := by
          gcongr
    have hNC_T : ‖gNCoeff n‖ * ‖gT n k‖ ≤ (1 / 16 : ℝ) ^ n * A * Real.exp (2.25 * |k.im|) := by
      have hnc_eq : ‖gNCoeff n‖ = (Nat.centralBinom n : ℝ) ^ 3 / (2 : ℝ) ^ (12 * n) := by
        unfold gNCoeff
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        ‖gNCoeff n‖ * ‖gT n k‖
            ≤ ((Nat.centralBinom n : ℝ) ^ 3 / (2 : ℝ) ^ (12 * n)) *
                ((Nat.centralBinom n : ℝ) * A * Real.exp (2.25 * |k.im|)) := by
              rw [hnc_eq]; exact mul_le_mul_of_nonneg_left hT_bd (by positivity)
        _ = ((Nat.centralBinom n : ℝ) ^ 4 / (2 : ℝ) ^ (12 * n)) * A * Real.exp (2.25 * |k.im|) := by
          ring
        _ ≤ (1 / 16 : ℝ) ^ n * A * Real.exp (2.25 * |k.im|) := by
          gcongr; exact centralBinom_pow4_div_pow12_le n
    have hk_norm : 1 + ‖k‖ ≤ 2 + |k.im| := by
      have hk_le := Complex.norm_le_abs_re_add_abs_im k
      have hre : |k.re| ≤ 1 := abs_le.mpr ⟨by linarith, hk1⟩
      linarith
    have h1y : 2 + |k.im| ≤ 4 * Real.exp (0.75 * |k.im|) := by
      have hy0 : 0 ≤ |k.im| := abs_nonneg k.im
      have hexp := Real.add_one_le_exp (0.75 * |k.im|)
      nlinarith
    have hP_bd : ‖gP n k‖ ≤ 1200 * (4 * (4 : ℝ) ^ n) * Real.exp (0.75 * |k.im|) := by
      calc
        ‖gP n k‖ ≤ 300 * ((n : ℝ) + 1) ^ 2 * (1 + ‖k‖) := norm_gP_le n k
        _ ≤ 300 * (4 * (2 : ℝ) ^ n) * (4 * Real.exp (0.75 * |k.im|)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (succ_sq_le_4_pow2 n) (by norm_num))
            (hk_norm.trans h1y) (by positivity) (by positivity)
        _ ≤ 1200 * (4 * (4 : ℝ) ^ n) * Real.exp (0.75 * |k.im|) := by
          have h24 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
          have hexp_pos : 0 ≤ Real.exp (0.75 * |k.im|) := (Real.exp_pos _).le
          nlinarith
    have hpi_inv : ‖(1 / (Real.pi : ℂ))‖ * Real.pi = 1 := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, inv_mul_cancel₀ Real.pi_pos.ne']
    have hexp_add : Real.exp (0.75 * |k.im|) * Real.exp (2.25 * |k.im|) = Real.exp (3 * |k.im|) := by
      rw [← Real.exp_add]; ring_nf
    have hpow4 : (4 : ℝ) ^ n * (1 / 16 : ℝ) ^ n = (1 / 4 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    unfold gG
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    calc
      ‖(1 / (Real.pi : ℂ))‖ * ‖gP n k‖ * ‖gNCoeff n‖ * ‖gPref k‖ * ‖gT n k‖
          = (‖(1 / (Real.pi : ℂ))‖ * ‖gPref k‖) * ‖gP n k‖ * (‖gNCoeff n‖ * ‖gT n k‖) := by ring
      _ ≤ (‖(1 / (Real.pi : ℂ))‖ * Real.pi) *
            (1200 * (4 * (4 : ℝ) ^ n) * Real.exp (0.75 * |k.im|)) *
            ((1 / 16 : ℝ) ^ n * A * Real.exp (2.25 * |k.im|)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpref (norm_nonneg _))
            hP_bd (norm_nonneg _) (by positivity)) hNC_T (by positivity) (by positivity)
      _ = 1 * (4800 * A) * (Real.exp (0.75 * |k.im|) * Real.exp (2.25 * |k.im|)) *
            ((4 : ℝ) ^ n * (1 / 16 : ℝ) ^ n) := by
          rw [hpi_inv]; ring
      _ ≤ (6000 * A * Real.exp (3 * |k.im|)) * (1 / 4 : ℝ) ^ n := by
          rw [hexp_add, hpow4]
          have hnn : 0 ≤ A * Real.exp (3 * |k.im|) * (1 / 4 : ℝ) ^ n := by positivity
          linarith
  set M : ℝ := 6000 * A * Real.exp (3 * |k.im|)
  have hgeom : Summable (fun n : ℕ => M * (1 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  have htsum : ∑' n : ℕ, M * (1 / 4 : ℝ) ^ n = C_strip * Real.exp (3 * |k.im|) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    dsimp [C_strip, M]
    ring
  calc
    ‖gSum k‖ = ‖∑' n : ℕ, gG n k‖ := rfl
    _ ≤ ∑' n : ℕ, ‖gG n k‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, M * (1 / 4 : ℝ) ^ n := Summable.tsum_le_tsum hterm hsum.norm hgeom
    _ = C_strip * Real.exp (3 * |k.im|) := htsum

/-! ## Section 7: Theorem 1 (`guillera_120_series_identity`) -/

private theorem gPref_zero : gPref 0 = (Real.pi : ℂ) := by
  unfold gPref
  have h012 : (0 : ℂ) + 1 / 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have h01 : (0 : ℂ) + 1 = ((1 : ℝ) : ℂ) := by norm_num
  rw [h012, h01, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Real.Gamma_one_half_eq,
    Real.Gamma_one]
  norm_num
  norm_cast
  exact Real.sq_sqrt Real.pi_pos.le

private theorem gPref_half : gPref (1 / 2 : ℂ) = ((4 / Real.pi : ℝ) : ℂ) := by
  unfold gPref
  have h1 : (1 / 2 : ℂ) + 1 / 2 = ((1 : ℝ) : ℂ) := by norm_num
  have h32 : (1 / 2 : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) := by norm_num
  rw [h1, h32, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Real.Gamma_one]
  have hr32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [hr32]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    norm_cast
    exact Real.sq_sqrt Real.pi_pos.le
  rw [div_pow, one_pow, mul_pow, hsq]
  field_simp
  ring

/-- The real term of Guillera's first `1 / π²` identity. -/
@[expose] public def guillera120Term (n : ℕ) : ℝ :=
  (((120 * n ^ 2 + 34 * n + 3 : ℕ) : ℝ) / (2 : ℝ) ^ (16 * n)) *
    (Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ) ^ 4

theorem gG_zero (n : ℕ) : gG n 0 = ((guillera120Term n : ℝ) : ℂ) := by
  have hT0 : gT n 0 =
      ((((Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ)) /
        (2 : ℝ) ^ (4 * n) : ℝ) : ℂ) := by
    unfold gT
    rw [show (1 / 2 - (0 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show (0 + 1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      cPoch_ofReal, cPoch_ofReal, pochhammer_one_eq_factorial]
    have hreal := pochhammer_half_2n_div_fac_sq n
    have hcoe := congrArg (fun x : ℝ => (x : ℂ)) hreal
    push_cast at hcoe ⊢
    exact hcoe
  have hP0 : gP n 0 = ((120 * (n : ℝ) ^ 2 + 34 * (n : ℝ) + 3 : ℝ) : ℂ) := by
    unfold gP; simp
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold gG gNCoeff guillera120Term
  rw [hT0, gPref_zero, hP0]
  push_cast
  have h16 : (2 : ℂ) ^ (16 * n) = (2 : ℂ) ^ (12 * n) * (2 : ℂ) ^ (4 * n) := by
    rw [← pow_add]
    congr 1
    omega
  field_simp
  rw [h16]
  ring

theorem gSum_zero : gSum 0 = ((∑' n : ℕ, guillera120Term n : ℝ) : ℂ) := by
  unfold gSum
  rw [show (fun n : ℕ => gG n 0) = fun n : ℕ => ((guillera120Term n : ℝ) : ℂ) from
    funext gG_zero]
  exact (Complex.ofReal_tsum guillera120Term).symm

theorem gSum_half : gSum (1 / 2 : ℂ) = ((32 / Real.pi ^ 2 : ℝ) : ℂ) := by
  have hvanish : ∀ n : ℕ, n ≠ 0 → gG n (1 / 2 : ℂ) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    unfold gG gT
    rw [show (1 / 2 - (1 / 2 : ℂ)) = 0 by ring, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      cPoch_zero_succ]
    simp
  have hG0 : gG 0 (1 / 2 : ℂ) = ((32 / Real.pi ^ 2 : ℝ) : ℂ) := by
    unfold gG gP gT gNCoeff
    rw [gPref_half]
    simp [cPoch]
    ring
  unfold gSum
  rw [tsum_eq_single 0 hvanish, hG0]

/--
**Guillera's (2002) First `1 / π²` Identity (Unconditional, `0` Hypotheses)**:
`∑' n : ℕ, ((120n² + 34n + 3) / 2^(16n)) * C(4n, 2n) * C(2n, n)^4 = 32 / π²`.
-/
theorem guillera_120_series_identity :
    ∑' n : ℕ, (((120 * n ^ 2 + 34 * n + 3 : ℕ) : ℝ) / (2 ^ (16 * n) : ℝ)) *
      (Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ) ^ 4 = 32 / (Real.pi ^ 2) := by
  have ⟨C, hC, hbd⟩ := norm_gSum_le
  have hc_lt : (3 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hconst := GuilleraPi2.PeriodicCarlson.periodic_carlson_strip
    (by norm_num : (0 : ℝ) < 1 / 2)
    differentiableOn_gSum
    (fun k hk => gSum_add_one hk)
    ⟨C, 3, hC, hc_lt, hbd⟩
    0 (1 / 2)
    (by norm_num)
    (by norm_num)
  rw [gSum_zero, gSum_half] at hconst
  exact Complex.ofReal_injective hconst

/-! ## Section 8: Diagonal Telescoping & Theorem 2 (`guillera_820_series_identity`) -/

private theorem diagonal_wz_telescope {F G : ℕ → ℕ → ℂ}
    (_hF0 : ∀ k, F 0 k = 0)
    (hwz : ∀ n k, F (n + 1) k - F n k = G n (k + 1) - G n k) (N : ℕ) :
    ∑ n ∈ Finset.range N, (G n n + F (n + 1) n) =
      (∑ n ∈ Finset.range N, G n 0) + ∑ k ∈ Finset.range N, F N k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have htel : ∑ k ∈ Finset.range N, (F (N + 1) k - F N k) = G N N - G N 0 := by
      have h1 : ∑ k ∈ Finset.range N, (F (N + 1) k - F N k) =
          ∑ k ∈ Finset.range N, (G N (k + 1) - G N k) :=
        Finset.sum_congr rfl fun k _ => hwz N k
      rw [h1, Finset.sum_range_sub (fun k => G N k) N]
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => G n 0),
      Finset.sum_range_succ (fun k => F (N + 1) k)]
    have hdiff : ∑ k ∈ Finset.range N, F (N + 1) k =
        (∑ k ∈ Finset.range N, F N k) + (G N N - G N 0) := by
      rw [← htel, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    ring

private theorem pochhammer_half_mul_le (a b : ℕ) :
    pochhammer (1 / 2) a * pochhammer (1 / 2) b ≤ pochhammer (1 / 2) (a + b) := by
  induction b with
  | zero => simp [pochhammer]
  | succ b ih =>
    rw [← Nat.add_assoc, pochhammer_succ, pochhammer_succ, ← mul_assoc]
    have hstep : (1 / 2 : ℝ) + (b : ℝ) ≤ (1 / 2 : ℝ) + ((a + b : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) a]
    exact mul_le_mul ih hstep (by positivity) (by
      clear ih hstep
      induction (a + b) with
      | zero => simp [pochhammer]
      | succ m ihm => rw [pochhammer_succ]; exact mul_nonneg ihm (by positivity))

private theorem pochhammer_half_nonneg (n : ℕ) : 0 ≤ pochhammer (1 / 2) n := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih => rw [pochhammer_succ]; positivity

private theorem norm_cPoch_half_sub_nat_self (a : ℕ) :
    ‖cPoch (1 / 2 - (a : ℂ)) a‖ = pochhammer (1 / 2) a := by
  induction a with
  | zero => simp [cPoch, pochhammer]
  | succ a ih =>
    have hsub : (1 / 2 - ((a + 1 : ℕ) : ℂ)) = (1 / 2 - (a : ℂ)) - 1 := by
      push_cast; ring
    rw [hsub, cPoch_sub_one_succ, norm_mul, ih, pochhammer_succ]
    have hnorm : ‖(1 / 2 - (a : ℂ)) - 1‖ = 1 / 2 + (a : ℝ) := by
      have hcoe : (1 / 2 - (a : ℂ)) - 1 = (-((1 / 2 + (a : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcoe, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm, mul_comm]

private theorem cPoch_add (z : ℂ) (a b : ℕ) :
    cPoch z (a + b) = cPoch z a * cPoch (z + a) b := by
  induction b with
  | zero => simp [cPoch]
  | succ b ih =>
    rw [← Nat.add_assoc, cPoch_succ, ih, cPoch_succ]
    push_cast
    ring

private theorem norm_cPoch_half_sub_nat_le (k M : ℕ) (hkM : k ≤ M) :
    ‖cPoch (1 / 2 - (k : ℂ)) M‖ ≤ pochhammer (1 / 2) M := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hkM
  rw [cPoch_add, norm_mul, norm_cPoch_half_sub_nat_self]
  have hhalf : (1 / 2 - (k : ℂ)) + (k : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hhalf, cPoch_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pochhammer_half_nonneg b)]
  exact pochhammer_half_mul_le k b

private theorem tendsto_diag_tail_zero :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, gF N (k : ℂ)) atTop (𝓝 (0 : ℂ)) := by
  have htend_geom : Tendsto (fun N : ℕ => 2048 * (N : ℝ) * (1 / 8 : ℝ) ^ N) atTop (𝓝 0) := by
    have hgeom : ∀ N : ℕ, 2048 * (N : ℝ) * (1 / 8 : ℝ) ^ N ≤ 2048 * (1 / 4 : ℝ) ^ N := by
      intro N
      have hN2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
        have hnat : N ≤ 2 ^ N := by
          induction N with
          | zero => norm_num
          | succ m ih =>
            by_cases hm : m = 0
            · subst hm; norm_num
            · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              rw [pow_succ]; omega
        exact_mod_cast hnat
      calc
        2048 * (N : ℝ) * (1 / 8 : ℝ) ^ N ≤ 2048 * (2 : ℝ) ^ N * (1 / 8 : ℝ) ^ N := by gcongr
        _ = 2048 * ((2 : ℝ) ^ N * (1 / 8 : ℝ) ^ N) := by ring
        _ = 2048 * ((2 : ℝ) * (1 / 8 : ℝ)) ^ N := by rw [← mul_pow]
        _ = 2048 * (1 / 4 : ℝ) ^ N := by norm_num
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (2048 : ℝ)
    rw [mul_zero] at h0
    exact squeeze_zero (fun _ => by positivity) hgeom h0
  have hbound : ∀ N : ℕ,
      ‖∑ k ∈ Finset.range N, gF N (k : ℂ)‖ ≤ 2048 * (N : ℝ) * (1 / 8 : ℝ) ^ N := by
    intro N
    cases N with
    | zero => simp
    | succ m =>
      have hterm : ∀ k ∈ Finset.range (m + 1),
          ‖gF (m + 1) (k : ℂ)‖ ≤ 2048 * (1 / 8 : ℝ) ^ (m + 1) := by
        intro k hk
        have hkm : k ≤ 2 * m + 1 := by
          have := Finset.mem_range.mp hk
          omega
        have hk0 : (0 : ℝ) ≤ ((k : ℂ)).re := by simp
        have hpref := norm_gPref_le_pi hk0
        have hnum := norm_cPoch_half_sub_nat_le k (2 * m + 1) hkm
        have hpoch_le : pochhammer (1 / 2) (2 * m + 1) ≤ pochhammer (1 / 2) (2 * (m + 1)) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pochhammer_succ]
          have h1 : (1 : ℝ) ≤ 1 / 2 + ((2 * m + 1 : ℕ) : ℝ) := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
          exact le_mul_of_one_le_right (pochhammer_half_nonneg (2 * m + 1)) h1
        have hB_ge := factorial_le_norm_cPoch_add_one hk0 (m + 1)
        have hB_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
        have hpi_inv : ‖(1 / (Real.pi : ℂ))‖ * Real.pi = 1 := by
          rw [one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, inv_mul_cancel₀ Real.pi_pos.ne']
        have hnc_eq : ‖gNCoeff (m + 1)‖ =
            (Nat.centralBinom (m + 1) : ℝ) ^ 3 / (2 : ℝ) ^ (12 * (m + 1)) := by
          unfold gNCoeff
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hfrac : ‖cPoch (1 / 2 - (k : ℂ)) (2 * m + 1) /
            (cPoch ((k : ℂ) + 1) (m + 1)) ^ 2‖ ≤
            ((Nat.centralBinom (2 * (m + 1)) : ℝ) * (Nat.centralBinom (m + 1) : ℝ)) /
              (2 : ℝ) ^ (4 * (m + 1)) := by
          rw [norm_div, norm_pow, ← pochhammer_half_2n_div_fac_sq (m + 1), div_le_div_iff₀
            (pow_pos (lt_of_lt_of_le hB_pos hB_ge) 2) (pow_pos hB_pos 2)]
          have hp_nn : 0 ≤ pochhammer (1 / 2) (2 * (m + 1)) := pochhammer_half_nonneg _
          calc
            ‖cPoch (1 / 2 - (k : ℂ)) (2 * m + 1)‖ * ((m + 1).factorial : ℝ) ^ 2
                ≤ pochhammer (1 / 2) (2 * (m + 1)) * ((m + 1).factorial : ℝ) ^ 2 := by
                  gcongr; exact hnum.trans hpoch_le
            _ ≤ pochhammer (1 / 2) (2 * (m + 1)) * ‖cPoch ((k : ℂ) + 1) (m + 1)‖ ^ 2 := by
                  gcongr
        have hm1_cube : ‖256 * ((m + 1 : ℕ) : ℂ) ^ 3‖ ≤ 2048 * (2 : ℝ) ^ (m + 1) := by
          have hcoe : ‖256 * ((m + 1 : ℕ) : ℂ) ^ 3‖ = 256 * ((m : ℝ) + 1) ^ 3 := by
            have h1 : 256 * ((m + 1 : ℕ) : ℂ) ^ 3 = ((256 * ((m : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
              push_cast; ring
            rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rw [hcoe]
          have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
          have h8le : 8 * (2 : ℝ) ^ m ≤ 8 * (2 : ℝ) ^ (m + 1) := by linarith
          calc
            256 * ((m : ℝ) + 1) ^ 3 ≤ 256 * (8 * (2 : ℝ) ^ m) := by gcongr; exact succ_cube_le_8_pow2 m
            _ ≤ 256 * (8 * (2 : ℝ) ^ (m + 1)) := by linarith
            _ = 2048 * (2 : ℝ) ^ (m + 1) := by ring
        have hcb_bd : ((Nat.centralBinom (m + 1) : ℝ) ^ 3 / (2 : ℝ) ^ (12 * (m + 1))) *
            (((Nat.centralBinom (2 * (m + 1)) : ℝ) * (Nat.centralBinom (m + 1) : ℝ)) /
              (2 : ℝ) ^ (4 * (m + 1))) ≤ (1 / 16 : ℝ) ^ (m + 1) := by
          have hpow : (2 : ℝ) ^ (12 * (m + 1)) * (2 : ℝ) ^ (4 * (m + 1)) =
              (2 : ℝ) ^ (16 * (m + 1)) := by
            rw [← pow_add]; congr 1; omega
          have heq : ((Nat.centralBinom (m + 1) : ℝ) ^ 3 / (2 : ℝ) ^ (12 * (m + 1))) *
              (((Nat.centralBinom (2 * (m + 1)) : ℝ) * (Nat.centralBinom (m + 1) : ℝ)) /
                (2 : ℝ) ^ (4 * (m + 1))) =
              ((Nat.centralBinom (2 * (m + 1)) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) ^ 4) /
                (2 : ℝ) ^ (16 * (m + 1)) := by
            rw [← hpow]; ring
          rw [heq]
          exact centralBinom_4n_mul_2n_pow4_le (m + 1)
        rw [gF_succ m (k : ℂ), norm_mul, norm_mul, norm_mul, norm_mul]
        calc
          ‖(1 / (Real.pi : ℂ))‖ * ‖256 * ((m + 1 : ℕ) : ℂ) ^ 3‖ * ‖gNCoeff (m + 1)‖ *
              ‖gPref (k : ℂ)‖ * ‖cPoch (1 / 2 - (k : ℂ)) (2 * m + 1) / (cPoch ((k : ℂ) + 1) (m + 1)) ^ 2‖
              = (‖(1 / (Real.pi : ℂ))‖ * ‖gPref (k : ℂ)‖) * ‖256 * ((m + 1 : ℕ) : ℂ) ^ 3‖ *
                  (‖gNCoeff (m + 1)‖ *
                    ‖cPoch (1 / 2 - (k : ℂ)) (2 * m + 1) / (cPoch ((k : ℂ) + 1) (m + 1)) ^ 2‖) := by
                ring
          _ ≤ (‖(1 / (Real.pi : ℂ))‖ * Real.pi) * (2048 * (2 : ℝ) ^ (m + 1)) *
                (‖gNCoeff (m + 1)‖ *
                  (((Nat.centralBinom (2 * (m + 1)) : ℝ) * (Nat.centralBinom (m + 1) : ℝ)) /
                    (2 : ℝ) ^ (4 * (m + 1)))) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpref (norm_nonneg _))
                hm1_cube (norm_nonneg _) (by positivity))
                (mul_le_mul_of_nonneg_left hfrac (norm_nonneg _)) (by positivity) (by positivity)
          _ ≤ 1 * (2048 * (2 : ℝ) ^ (m + 1)) * (1 / 16 : ℝ) ^ (m + 1) := by
              rw [hpi_inv, hnc_eq]
              gcongr
          _ = 2048 * ((2 : ℝ) ^ (m + 1) * (1 / 16 : ℝ) ^ (m + 1)) := by ring
          _ = 2048 * ((2 : ℝ) * (1 / 16 : ℝ)) ^ (m + 1) := by rw [← mul_pow]
          _ = 2048 * (1 / 8 : ℝ) ^ (m + 1) := by norm_num
      calc
        ‖∑ k ∈ Finset.range (m + 1), gF (m + 1) (k : ℂ)‖
            ≤ ∑ k ∈ Finset.range (m + 1), ‖gF (m + 1) (k : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (m + 1), (2048 * (1 / 8 : ℝ) ^ (m + 1)) :=
          Finset.sum_le_sum hterm
        _ = 2048 * ((m + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hbound htend_geom

private theorem gamma_half_add_nat (n : ℕ) :
    Real.Gamma (1 / 2 + (n : ℝ)) = pochhammer (1 / 2) n * Real.sqrt Real.pi := by
  induction n with
  | zero =>
    simp [pochhammer]
    norm_num [Real.Gamma_one_half_eq]
  | succ n ih =>
    rw [show 1 / 2 + ((n + 1 : ℕ) : ℝ) = (1 / 2 + (n : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih, pochhammer_succ]
    ring

private theorem gPref_nat (n : ℕ) :
    gPref (n : ℂ) =
      ((Real.pi * ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n) ^ 2 : ℝ) : ℂ) := by
  have h12 : ((n : ℂ) + 1 / 2) = ((1 / 2 + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have h1 : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
  have hreal : (Real.Gamma (1 / 2 + (n : ℝ)) / Real.Gamma ((n + 1 : ℕ) : ℝ)) ^ 2 =
      Real.pi * ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n) ^ 2 := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [gamma_half_add_nat, hcast, Real.Gamma_nat_eq_factorial,
      ← pochhammer_half_div_factorial_eq_centralBinom]
    rw [mul_div_right_comm, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  unfold gPref
  rw [h12, h1, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  have hcoe := congrArg (fun x : ℝ => (x : ℂ)) hreal
  push_cast at hcoe ⊢
  exact hcoe

private theorem cPoch_half_sub_nat_twice (n : ℕ) :
    cPoch (1 / 2 - (n : ℂ)) (2 * n) =
      (-1 : ℂ) ^ n * ((pochhammer (1 / 2) n : ℝ) : ℂ) ^ 2 := by
  induction n with
  | zero => simp [cPoch, pochhammer]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      show 1 / 2 - ((n + 1 : ℕ) : ℂ) = (1 / 2 - (n : ℂ)) - 1 by push_cast; ring,
      cPoch_sub_one_succ, show 2 * n + 1 = (2 * n) + 1 by omega, cPoch_succ, ih, pochhammer_succ]
    push_cast
    ring

private theorem pochhammer_nat_add_one (n : ℕ) :
    pochhammer ((n : ℝ) + 1) n = (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) := by
  have hmul : (n.factorial : ℝ) * pochhammer ((n : ℝ) + 1) n = ((2 * n).factorial : ℝ) := by
    have hnat : ∀ k : ℕ, (k.factorial : ℝ) * pochhammer ((k : ℝ) + 1) n = ((k + n).factorial : ℝ) := by
      intro k
      induction n generalizing k with
      | zero => simp [pochhammer]
      | succ n ihn =>
        rw [pochhammer_succ, ← mul_assoc, ihn k, show k + (n + 1) = (k + n) + 1 by omega,
          Nat.factorial_succ]
        push_cast
        ring
    have h := hnat n
    rw [show n + n = 2 * n by omega] at h
    exact h
  have hcb_r : ((2 * n).factorial : ℝ) =
      (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast (centralBinom_mul_fac_sq n).symm
  have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [hcb_r] at hmul
  exact mul_left_cancel₀ hfn (by linear_combination hmul)

/-- The real term of Guillera's second `1 / π²` identity (scaled by `1 / 4`). -/
@[expose] public def guillera820QuarterTerm (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) * ((-1 : ℝ) ^ n * ((820 * n ^ 2 + 180 * n + 13 : ℕ) : ℝ) / (2 : ℝ) ^ (20 * n)) *
    (Nat.centralBinom n : ℝ) ^ 5

theorem diag_wz_term_eq (n : ℕ) :
    gG n (n : ℂ) + gF (n + 1) (n : ℂ) = ((guillera820QuarterTerm n : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfn_ne : (n.factorial : ℂ) ≠ 0 := by positivity
  have hcb_ne : (Nat.centralBinom n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.centralBinom_pos n).ne'
  have h2n1_ne : (2 * (n : ℂ) + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB : cPoch ((n : ℂ) + 1) n = ((Nat.centralBinom n : ℝ) : ℂ) * (n.factorial : ℂ) := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, cPoch_ofReal]
    exact_mod_cast pochhammer_nat_add_one n
  have hB1 : cPoch ((n : ℂ) + 1) (n + 1) =
      ((Nat.centralBinom n : ℝ) : ℂ) * (n.factorial : ℂ) * (2 * (n : ℂ) + 1) := by
    rw [cPoch_succ, hB]
    ring
  have hpoch_cb : ((pochhammer (1 / 2) n : ℝ) : ℂ) =
      ((Nat.centralBinom n : ℝ) : ℂ) * (n.factorial : ℂ) / (4 : ℂ) ^ n := by
    have hr := pochhammer_half_div_factorial_eq_centralBinom n
    have hr' : pochhammer (1 / 2) n = (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) / (4 : ℝ) ^ n := by
      have hfnr : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff hfnr] at hr
      rw [hr]; ring
    exact_mod_cast hr'
  have hA : cPoch (1 / 2 - (n : ℂ)) (2 * n) =
      (-1 : ℂ) ^ n * (((Nat.centralBinom n : ℝ) : ℂ) * (n.factorial : ℂ) / (4 : ℂ) ^ n) ^ 2 := by
    rw [cPoch_half_sub_nat_twice, hpoch_cb]
  have hA1 : cPoch (1 / 2 - (n : ℂ)) (2 * n + 1) =
      cPoch (1 / 2 - (n : ℂ)) (2 * n) * ((n : ℂ) + 1 / 2) := by
    rw [cPoch_succ]; push_cast; ring_nf
  have hcb_succ : (Nat.centralBinom (n + 1) : ℂ) =
      2 * (2 * (n : ℂ) + 1) * (Nat.centralBinom n : ℂ) / ((n : ℂ) + 1) := by
    have hc := centralBinom_succ_eq n
    have hcc : (Nat.centralBinom (n + 1) : ℂ) * ((n : ℂ) + 1) =
        2 * (2 * (n : ℂ) + 1) * (Nat.centralBinom n : ℂ) := by exact_mod_cast hc
    rw [← hcc]
    field_simp
  have hpow20 : (4 : ℂ) ^ (2 * n) * ((4 : ℂ) ^ n) ^ 2 * (2 : ℂ) ^ (12 * n) = (2 : ℂ) ^ (20 * n) := by
    rw [show (4 : ℂ) = (2 : ℂ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hGnn : gG n (n : ℂ) =
      (-1 : ℂ) ^ n * (204 * (n : ℂ) ^ 2 + 44 * (n : ℂ) + 3) * (Nat.centralBinom n : ℂ) ^ 5 /
        (2 : ℂ) ^ (20 * n) := by
    unfold gG gP gT gNCoeff
    rw [gPref_nat, hA, hB]
    push_cast
    field_simp
    rw [← hpow20, show (4 : ℂ) ^ (2 * n) = ((4 : ℂ) ^ n) ^ 2 by
      rw [← pow_mul, mul_comm 2 n, pow_mul]]
    ring
  have hF1n : gF (n + 1) (n : ℂ) =
      (1 / 4 : ℂ) * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ 2 * (Nat.centralBinom n : ℂ) ^ 5 /
        (2 : ℂ) ^ (20 * n) := by
    rw [gF_succ n (n : ℂ), gPref_nat, hA1, hA, hB1]
    unfold gNCoeff
    push_cast
    rw [hcb_succ]
    have hpow12 : (2 : ℂ) ^ (12 * (n + 1)) = (2 : ℂ) ^ (12 * n) * 4096 := by
      rw [mul_add, mul_one, pow_add]; norm_num
    rw [hpow12]
    field_simp
    rw [← hpow20]
    ring
  rw [hGnn, hF1n]
  unfold guillera820QuarterTerm
  push_cast
  ring

/--
**Guillera's (2002) Second `1 / π²` Identity (Unconditional, `0` Hypotheses)**:
`∑' n : ℕ, ((-1)^n * (820n² + 180n + 13) / 2^(20n)) * C(2n, n)^5 = 128 / π²`.
-/
theorem guillera_820_series_identity :
    ∑' n : ℕ, ((-1 : ℝ) ^ n * ((820 * n ^ 2 + 180 * n + 13 : ℕ) : ℝ) / (2 ^ (20 * n) : ℝ)) *
      (Nat.centralBinom n : ℝ) ^ 5 = 128 / (Real.pi ^ 2) := by
  have hquarter_sum :
      ∑' n : ℕ, ((guillera820QuarterTerm n : ℝ) : ℂ) = ((32 / Real.pi ^ 2 : ℝ) : ℂ) := by
    have hsG : Summable (fun n : ℕ => gG n 0) := summable_gG (by norm_num)
    have htendG : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, gG n 0) atTop
        (𝓝 (gSum 0)) := hsG.hasSum.tendsto_sum_nat
    have hdiag_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (gG n (n : ℂ) + gF (n + 1) (n : ℂ)))
        atTop (𝓝 (gSum 0)) := by
      have hcongr : (fun N : ℕ => ∑ n ∈ Finset.range N, (gG n (n : ℂ) + gF (n + 1) (n : ℂ))) =
          (fun N : ℕ => (∑ n ∈ Finset.range N, gG n 0) + ∑ k ∈ Finset.range N, gF N (k : ℂ)) := by
        ext N
        simpa only [Nat.cast_zero] using diagonal_wz_telescope
          (F := fun n k => gF n (k : ℂ)) (G := fun n k => gG n (k : ℂ))
          (fun k => gF_zero (k : ℂ))
          (fun n (k : ℕ) => by
            have hk_gt : -(1 / 2 : ℝ) < ((k : ℂ)).re := by
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              simpa [Complex.natCast_re] using lt_of_lt_of_le (by norm_num : -(1 / 2 : ℝ) < 0) hk0
            simpa only [Nat.cast_add, Nat.cast_one] using g_wz_eq n hk_gt) N
      rw [hcongr]
      simpa only [add_zero] using htendG.add tendsto_diag_tail_zero
    have hsum820_eq : (fun n : ℕ => ((guillera820QuarterTerm n : ℝ) : ℂ)) =
        fun n : ℕ => gG n (n : ℂ) + gF (n + 1) (n : ℂ) :=
      funext (fun n => (diag_wz_term_eq n).symm)
    rw [hsum820_eq]
    have hsum_diag : Summable (fun n : ℕ => gG n (n : ℂ) + gF (n + 1) (n : ℂ)) := by
      rw [← hsum820_eq]
      have hreal_sum : Summable guillera820QuarterTerm := by
        refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 4000) fun n => ?_
        unfold guillera820QuarterTerm
        have hneg1 : |(-1 : ℝ) ^ n| = 1 := by simp
        have h1 : (0 : ℝ) ≤ (Nat.centralBinom n : ℝ) := by positivity
        have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (20 * n) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
          abs_div, abs_mul, hneg1, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg h2,
          abs_of_nonneg (pow_nonneg h1 5)]
        have hcb5 : (Nat.centralBinom n : ℝ) ^ 5 ≤ (4 : ℝ) ^ (5 * n) := by
          calc
            (Nat.centralBinom n : ℝ) ^ 5 ≤ ((4 : ℝ) ^ n) ^ 5 :=
              pow_le_pow_left₀ h1 (centralBinom_le_pow4 n) 5
            _ = (4 : ℝ) ^ (5 * n) := by rw [← pow_mul]; ring_nf
        have hpoly : ((820 * n ^ 2 + 180 * n + 13 : ℕ) : ℝ) ≤ 4000 * (4 : ℝ) ^ n := by
          push_cast
          nlinarith [succ_sq_le_4_pow2 n,
            show (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n from pow_le_pow_left₀ (by norm_num) (by norm_num) n]
        have hpow_div : (4 : ℝ) ^ n * (4 : ℝ) ^ (5 * n) / (2 : ℝ) ^ (20 * n) = (1 / 256 : ℝ) ^ n := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add,
            div_eq_iff (by positivity),
            show (2 : ℝ) ^ (20 * n) = ((2 : ℝ) ^ 20) ^ n by rw [← pow_mul],
            ← mul_pow, show (1 / 256 : ℝ) * (2 : ℝ) ^ 20 = (2 : ℝ) ^ 12 by norm_num, ← pow_mul]
          congr 1
          omega
        calc
          (1 / 4 : ℝ) * (((820 * n ^ 2 + 180 * n + 13 : ℕ) : ℝ) / (2 : ℝ) ^ (20 * n)) *
              (Nat.centralBinom n : ℝ) ^ 5
              ≤ (4000 * (4 : ℝ) ^ n / (2 : ℝ) ^ (20 * n)) * (Nat.centralBinom n : ℝ) ^ 5 := by
                have h41 : (1 / 4 : ℝ) * ((820 * n ^ 2 + 180 * n + 13 : ℕ) : ℝ) ≤
                    4000 * (4 : ℝ) ^ n := by linarith
                rw [mul_div_assoc']
                gcongr
          _ ≤ (4000 * (4 : ℝ) ^ n / (2 : ℝ) ^ (20 * n)) * (4 : ℝ) ^ (5 * n) := by
                gcongr
          _ = 4000 * ((4 : ℝ) ^ n * (4 : ℝ) ^ (5 * n) / (2 : ℝ) ^ (20 * n)) := by ring
          _ = 4000 * (1 / 256 : ℝ) ^ n := by rw [hpow_div]
          _ ≤ 4000 * (1 / 2 : ℝ) ^ n := by
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by norm_num)
      exact Complex.ofRealCLM.summable hreal_sum
    have huniq := tendsto_nhds_unique hsum_diag.hasSum.tendsto_sum_nat hdiag_lim
    rw [huniq]
    have h120 := guillera_120_series_identity
    rw [gSum_zero]
    have h120' : ∑' n : ℕ, guillera120Term n = 32 / Real.pi ^ 2 := h120
    rw [h120']
  have hreal_quarter : ∑' n : ℕ, guillera820QuarterTerm n = 32 / Real.pi ^ 2 := by
    have heq : (∑' n : ℕ, ((guillera820QuarterTerm n : ℝ) : ℂ)) =
        ((∑' n : ℕ, guillera820QuarterTerm n : ℝ) : ℂ) :=
      (Complex.ofReal_tsum guillera820QuarterTerm).symm
    rw [heq] at hquarter_sum
    exact Complex.ofReal_injective hquarter_sum
  have hmul4 :
      (fun n : ℕ => ((-1 : ℝ) ^ n * ((820 * n ^ 2 + 180 * n + 13 : ℕ) : ℝ) /
        (2 : ℝ) ^ (20 * n)) * (Nat.centralBinom n : ℝ) ^ 5) =
      fun n : ℕ => 4 * guillera820QuarterTerm n := by
    ext n
    unfold guillera820QuarterTerm
    ring
  rw [hmul4, tsum_mul_left, hreal_quarter]
  ring

end GuilleraPi2.GuilleraPi2Unconditional
