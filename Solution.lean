module

public import GuilleraPi2Proof

public section

/-!
# Proved Guillera `1 / π²` solutions

Comparator connects these declarations to the identical Challenge statements and
checks them against the permitted standard Lean axioms.
-/

namespace GuilleraPi2

theorem guillera_120_series_identity :
    ∑' n : ℕ, (((120 * n ^ 2 + 34 * n + 3 : ℕ) : ℝ) / (2 ^ (16 * n) : ℝ)) *
      (Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ) ^ 4 = 32 / (Real.pi ^ 2) := by
  exact GuilleraPi2.GuilleraPi2Unconditional.guillera_120_series_identity

theorem guillera_820_series_identity :
    ∑' n : ℕ, ((-1 : ℝ) ^ n * ((820 * n ^ 2 + 180 * n + 13 : ℕ) : ℝ) / (2 ^ (20 * n) : ℝ)) *
      (Nat.centralBinom n : ℝ) ^ 5 = 128 / (Real.pi ^ 2) := by
  exact GuilleraPi2.GuilleraPi2Unconditional.guillera_820_series_identity

end GuilleraPi2
