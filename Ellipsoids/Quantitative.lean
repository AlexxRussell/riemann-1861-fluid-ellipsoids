module

public import Ellipsoids.ContactFloor
public import Ellipsoids.Quadratic
public import Ellipsoids.Jacobian
public import Ellipsoids.Virial

@[expose] public section

/-! Quantitative strict bounds for the two determinants. -/
noncomputable section
open Set Real
namespace Ellipsoid

private lemma kappa_chart {A : ℝ} {x : Plane} (hx : x ∈ U) :
    kappa A (chart x) = A/(x.2-x.1)^2 * ((x.1+x.2)^2*(4*(x.1*x.2))/((x.2-x.1)^2)^2) := by
  have he : (x.1+x.2)^2 - 4*(x.1*x.2) = (x.2-x.1)^2 := by ring
  simp only [kappa,(chart_exp hx).1,(chart_exp hx).2,he]

private lemma strict_scalar {A k h d s p : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hh : k < h) (hd : 0 < d) (hs : 0 < s) (hp : 0 < p) :
    8*A*k/(p*d^4) <
    A/d^2 * (s^2*(4*p)/(d^2)^2) * (h/((k+h)*k)) * (2*k*(-d/(s*p)))^2 := by
  have hpos := hk.trans hh
  calc
    _ = 8*A*k/(p*d^4) * 1 := (mul_one _).symm
    _ < 8*A*k/(p*d^4) * (2*h/(k+h)) := by
      exact mul_lt_mul_of_pos_left ((one_lt_div (by positivity)).mpr (by linarith)) (by positivity)
    _ = _ := by field_simp; ring

theorem quantitative_hessian {x : Plane} {A B : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hx : x ∈ U) (hs : stationary A B x) :
    8*A*kin A B x/((x.1*x.2)*(x.2-x.1)^4) <
      detForm (fderiv ℝ (fderiv ℝ (energy A B)) x) := by
  have ha := hx.1
  have hb := ha.trans hx.2
  have hd := sub_pos.mpr hx.2
  have hw := chart_mem hx
  have hk : 0 < kin A B x := by rw [← rot_chart A B hx]; exact rot_pos hA hB hw
  have hh : kin A B x < -energy A B x := by
    obtain ⟨hv,hp⟩ := virial hx hs
    unfold energy
    linarith
  have hn := hk.trans hh
  have he := ambient_floor analysisLaws hA hB hx hs (neg_pos.mp hn)
  have hc : 0 < kappa A (chart x) := by rw [kappa_chart hx]; positivity
  have eh : positiveHessian (energy A B) x :=
    (strict_minimum analysisLaws hA hB hx hs (neg_pos.mp hn)).1
  have hf := determinant_floor (M := fderiv ℝ (fderiv ℝ (energy A B)) x)
    (T := fderiv ℝ chart x) (k := kin A B x) (e := coupling A (chart x))
    (d := -energy A B x / ((kin A B x + -energy A B x)*kin A B x))
    hc (by positivity) (eh e₁ (by simp [e₁])) he
  rw [chart_determinant hx, kappa_chart hx] at hf
  exact (strict_scalar hA hk hh hd (add_pos ha hb) (mul_pos ha hb)).trans_le hf

theorem quantitative_jacobian {x : Plane} (hx : x ∈ D) :
    (phi x).1 * kin (phi x).1 (phi x).2 x * (x.2+x.1)^3 / ((x.1*x.2)*(x.2-x.1)) <
      -detPlane (fderiv ℝ phi x) := by
  have ha := hx.1.1
  have hb := ha.trans hx.1.2
  have hd := sub_pos.mpr hx.1.2
  have hs := add_pos hb ha
  have hh := quantitative_hessian hx.2.1 hx.2.2 hx.1 (stationary_phi hx.1)
  rw [jacobian_identity hx.1,neg_mul,neg_neg]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hh (by positivity))
  field_simp

end Ellipsoid

#print axioms Ellipsoid.quantitative_hessian
#print axioms Ellipsoid.quantitative_jacobian
