module

public import Ellipsoids.Force
public import Ellipsoids.SphereMoment

@[expose] public section

/-! A closed numerical lower bound, uniform in both orderings of the axes. -/
noncomputable section
open Set Real MeasureTheory
namespace Ellipsoid

def radialDensity (x y z t : ℝ) :=
  kernel (x^2) (y^2) (z^2) t * (t / ((t+x^2)*(t+z^2)))

def radial (x y z : ℝ) := ∫ t in Ioi (0:ℝ), radialDensity x y z t

lemma radial_integrable {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IntegrableOn (radialDensity x y z) (Ioi 0) := by
  have hk := kernel_integrable (pow_pos hx 2) (pow_pos hy 2) (pow_pos hz 2)
  apply (hk.mul_const (1/x^2)).mono' (Measurable.aestronglyMeasurable (by
    unfold radialDensity kernel; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have hp : 0 < kernel (x^2) (y^2) (z^2) t := by unfold kernel; positivity
  rw [Real.norm_eq_abs, radialDensity, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith only [sq_nonneg t, mul_nonneg (sq_nonneg x) (sq_nonneg z),
    mul_nonneg ht.le (sq_nonneg z)]

lemma radial_diagonal {b : ℝ} (hb : 0 < b) : radial b b b = 4/(15*b^3) := by
  have hd := integral_comp_mul_left_Ioi' (radialDensity b b b) 0 (pow_pos hb 2)
  rw [mul_zero, smul_eq_mul] at hd
  have he : 4 / (15*b^3) = (∫ t in Ioi (0:ℝ), Germs.moment t) / b^3 := by
    rw [Germs.moment_value]
    ring
  rw [radial, ← hd, he, ← integral_const_mul, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  simp only [radialDensity,Germs.moment,kernel]
  rw [show (b^2*t+b^2)*(b^2*t+b^2)*(b^2*t+b^2) =
      (b^3)^2*((t+1)*(t+1)*(t+1)) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (pow_pos hb 3).le, add_comm 1 t]
  have h1 : 0 < √((t+1)*(t+1)*(t+1)) := by positivity
  field_simp
  ring

lemma radial_bound {x y z b : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : x ≤ b) (hy' : y ≤ b) (hz' : z ≤ b) : 4/(15*b^3) ≤ radial x y z := by
  have hb := hx.trans_le hx'
  rw [← radial_diagonal hb]
  exact setIntegral_mono_on (radial_integrable hb hb hb) (radial_integrable hx hy hz)
    measurableSet_Ioi (by
      intro t ht
      change 0 < t at ht
      unfold radialDensity kernel
      gcongr)

lemma radial_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < radial x y z := by
  apply lt_of_lt_of_le _ (radial_bound hx hy hz (show x ≤ x+y+z by linarith)
    (by linarith) (by linarith))
  positivity

lemma force_radial {x y z : ℝ} (hx : 0 < x) (hc : (x*y)⁻¹ = z) :
    force x y = (x^2-z^2)/x * radial x y z := by
  rw [force, radial, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  simp only [partialDensity_identity hx ht, density, hc, radialDensity, div_eq_mul_inv, mul_inv_rev]
  ring

lemma force_sign {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : (x*y)⁻¹ = z) :
    (0 < force x y ↔ z < x) ∧ (force x y < 0 ↔ x < z) := by
  have hz : 0 < z := by rw [← hc]; positivity
  rw [force_radial hx hc]
  constructor
  · rw [mul_pos_iff_of_pos_right (radial_pos hx hy hz), div_pos_iff_of_pos_right hx,
        sub_pos, sq_lt_sq₀ hz.le hx.le]
  · rw [← neg_pos, ← neg_mul, ← neg_div, neg_sub, mul_pos_iff_of_pos_right (radial_pos hx hy hz),
        div_pos_iff_of_pos_right hx, sub_pos, sq_lt_sq₀ hx.le hz.le]

end Ellipsoid
