module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

/-!
# Guillera `1 / π²` benchmark

This module is the small statement surface intended for Palomar Comparator.
It deliberately leaves the theorems unproved; `Solution.lean` supplies the
machine-checked proofs from the same repository snapshot.
-/

namespace GuilleraPi2

/-- Guillera's (2002) first `1 / π²` central-binomial series identity. -/
theorem guillera_120_series_identity :
    ∑' n : ℕ, (((120 * n ^ 2 + 34 * n + 3 : ℕ) : ℝ) / (2 ^ (16 * n) : ℝ)) *
      (Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ) ^ 4 = 32 / (Real.pi ^ 2) := by
  sorry

/-- Guillera's (2002) second `1 / π²` central-binomial series identity. -/
theorem guillera_820_series_identity :
    ∑' n : ℕ, ((-1 : ℝ) ^ n * ((820 * n ^ 2 + 180 * n + 13 : ℕ) : ℝ) / (2 ^ (20 * n) : ℝ)) *
      (Nat.centralBinom n : ℝ) ^ 5 = 128 / (Real.pi ^ 2) := by
  sorry

end GuilleraPi2
