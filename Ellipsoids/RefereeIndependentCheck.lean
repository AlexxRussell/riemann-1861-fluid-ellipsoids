module

public import Ellipsoids.Theorem

@[expose] public section

/-!
Standalone statement of Question 10 in the original two real variables.
The energy, criticality, second variation and domain are written out again.
The proof below must match them by definitional reduction alone.
-/
noncomputable section
open Set MeasureTheory

theorem Proof.fluid_ellipsoids_question_10 (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    let U : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.1 < x.2}
    let G : (ℝ × ℝ) → ℝ := fun x =>
      A / (x.2 - x.1)^2 + B / (x.2 + x.1)^2 -
        2 * ∫ t in Ioi (0 : ℝ), 1 / Real.sqrt ((t + x.1^2) * (t + x.2^2) *
          (t + ((x.1 * x.2)⁻¹)^2))
    (∃! x : ℝ × ℝ, x ∈ U ∧ HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) x) ∧
    ∀ x ∈ U, ContDiffAt ℝ 2 G x ∧
      (HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) x →
        G x < 0 ∧
        (∀ d : ℝ × ℝ, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) x d d) ∧
        ∀ y ∈ U, y ≠ x → G x < G y) := by
  exact Ellipsoid.riemann hA hB

#print axioms Proof.fluid_ellipsoids_question_10
#print axioms Ellipsoid.riemann
