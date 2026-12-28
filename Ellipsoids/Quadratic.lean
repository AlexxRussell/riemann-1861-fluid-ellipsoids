module

public import Ellipsoids.Rotation
public import Ellipsoids.JacobianCore

@[expose] public section

/-!
Recover an explicit lower bound for a two-dimensional determinant
from two squared linear forms. No symmetry assumption is required.
-/
noncomputable section
open Set Real
namespace Ellipsoid

private lemma cauchy2 {c d : ℝ} (a b x y : ℝ) :
    c*d*(a*y-x*b)^2 ≤ (c*a^2+d*b^2)*(c*x^2+d*y^2) := by
  nlinarith only [sq_nonneg (c*a*x+d*b*y)]

lemma determinant_floor {M : Form} {T : Plane →L[ℝ] Plane} {c d k e : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < M e₁ e₁)
    (h : ∀ v, c*(stretch (T v))^2 + d*(rate k e (T v))^2 ≤ M v v) :
    c*d*(2*k*detPlane T)^2 ≤ detForm M := by
  let v := (-M e₂ e₁) • e₁ + (M e₁ e₁) • e₂
  have hid : M v v = M e₁ e₁ * detForm M := by
    simp only [v,detForm,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  have ht : stretch (T e₁) * rate k e (T v) - stretch (T v) * rate k e (T e₁) =
      M e₁ e₁ * (2*k*detPlane T) := by
    simp only [v,stretch,rate,detPlane,map_add,map_smul,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hh := (cauchy2 (c := c) (d := d) (stretch (T e₁)) (rate k e (T e₁))
    (stretch (T v)) (rate k e (T v))).trans
      (mul_le_mul (h e₁) (h v) (by positivity) hp.le)
  rw [ht,hid] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [hh]

theorem chart_derivative {x : Plane} (hx : x ∈ U) (d : Plane) :
    fderiv ℝ chart x d =
      ((d.1+d.2)/(x.1+x.2), (d.1*x.2+x.1*d.2)/(x.1*x.2)) := by
  have ha := hx.1
  have hb := ha.trans hx.2
  have hl : HasDerivAt (fun t : ℝ => x+t • d) d 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const d)
  have hcomp := ((chart_smooth hx).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) hl (by simp)
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  have h₁' : HasDerivAt (fun t : ℝ => (x+t • d).1) d.1 0 := h₁
  have h₂' : HasDerivAt (fun t : ℝ => (x+t • d).2) d.2 0 := h₂
  have hd := ((h₁'.fun_add h₂').log (by simp only [zero_smul,add_zero]; positivity)).prodMk
    ((h₁'.fun_mul h₂').log (by simp only [zero_smul,add_zero]; positivity))
  simpa only [zero_smul,add_zero] using hcomp.unique hd

theorem chart_determinant {x : Plane} (hx : x ∈ U) :
    detPlane (fderiv ℝ chart x) = -(x.2-x.1)/((x.1+x.2)*(x.1*x.2)) := by
  rw [detPlane,chart_derivative hx,chart_derivative hx]
  simp only [e₁,e₂,zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one]
  have ha := hx.1
  have hb := ha.trans hx.2
  field_simp
  ring

end Ellipsoid
