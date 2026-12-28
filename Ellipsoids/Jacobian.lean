module

public import Ellipsoids.Bijection
public import Ellipsoids.JacobianCore

@[expose] public section

noncomputable section
open Real Set
namespace Ellipsoid

theorem jacobian_identity {x : Plane} (hx : x ∈ U) :
    detPlane (fderiv ℝ phi x) = -((x.2-x.1)^3 * (x.2+x.1)^3 / 8) *
      detForm (fderiv ℝ (fderiv ℝ (energy (phi x).1 (phi x).2)) x) :=
  (jacobian_at hx (smooth_energy analysisLaws _ _ hx) (stationary_phi hx)).2

theorem jacobian_negative {x : Plane} (hx : x ∈ D) :
    DifferentiableAt ℝ phi x ∧ detPlane (fderiv ℝ phi x) < 0 := by
  have ha := hx.1.1
  have hb := ha.trans hx.1.2
  have hd := sub_pos.mpr hx.1.2
  obtain ⟨hf, he⟩ := jacobian_at hx.1 (smooth_energy analysisLaws _ _ hx.1) (stationary_phi hx.1)
  refine ⟨hf, ?_⟩
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (detForm_pos (shape_hessian hx))

end Ellipsoid
