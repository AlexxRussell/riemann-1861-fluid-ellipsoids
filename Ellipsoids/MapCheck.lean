module

public import Ellipsoids.Jacobian

@[expose] public section

/-! Direct version of the two-equation test, with no regularity assumptions. -/
noncomputable section
open Set MeasureTheory

theorem fluid_ellipsoids_parameter_map :
    let P := fun x y : ℝ => ∫ t in Ioi (0 : ℝ),
      (x^2 / (t + x^2) - ((x*y)⁻¹)^2 / (t + ((x*y)⁻¹)^2)) / x *
        (1 / Real.sqrt ((t+x^2)*(t+y^2)*(t+((x*y)⁻¹)^2)))
    let Φ : ℝ × ℝ → ℝ × ℝ := fun x =>
      ((x.2-x.1)^3 * (P x.2 x.1 - P x.1 x.2) / 2,
       (x.2+x.1)^3 * (P x.2 x.1 + P x.1 x.2) / 2)
    let T : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 ≤ q.2}
    let D := {x : ℝ × ℝ | (0 < x.1 ∧ x.1 < x.2) ∧ Φ x ∈ T}
    Set.BijOn Φ D T ∧ ∀ x ∈ D, DifferentiableAt ℝ Φ x ∧
      (fderiv ℝ Φ x (1,0)).1 * (fderiv ℝ Φ x (0,1)).2 -
        (fderiv ℝ Φ x (0,1)).1 * (fderiv ℝ Φ x (1,0)).2 < 0 := by
  exact ⟨Ellipsoid.bijection, fun _ hx => Ellipsoid.jacobian_negative hx⟩

#print axioms fluid_ellipsoids_parameter_map
#print axioms Ellipsoid.stationary_iff_phi
#print axioms Ellipsoid.shape_hessian
#print axioms Ellipsoid.partialDensity_identity
