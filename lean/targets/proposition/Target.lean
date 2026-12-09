import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-- The finite-exponent ℓᵖ norm on real triples. -/
noncomputable def hornichHlawkaLpThreeNorm (p : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (|x 0| ^ p + |x 1| ^ p + |x 2| ^ p) ^ (1 / p)

/-- The ℓ∞ norm on real triples. -/
def hornichHlawkaLInfThreeNorm (x : Fin 3 → ℝ) : ℝ :=
  max (max |x 0| |x 1|) |x 2|

/-- The norm inequality (2.2) from Marinescu and Niculescu. -/
def hornichHlawkaOnRealTriples (n : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ x y z : Fin 3 → ℝ, n (x + y) + n (y + z) + n (z + x) ≤
    n x + n y + n z + n (x + y + z)

/-- Problem 1 in arXiv:2407.03278v1, including the ℓ∞ endpoint. -/
def wishpool_target_prop : Prop :=
  (∀ p : ℝ, 2 < p → ¬ hornichHlawkaOnRealTriples (hornichHlawkaLpThreeNorm p)) ∧
    ¬ hornichHlawkaOnRealTriples hornichHlawkaLInfThreeNorm
