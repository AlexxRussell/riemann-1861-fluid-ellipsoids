module

public import Ellipsoids.Theorem
public import Ellipsoids.Virial
public import Ellipsoids.Harmonic

@[expose] public section

/-! The spherical normalization, strict comparison and global concavity. -/
noncomputable section
open Real Set Filter MeasureTheory Topology
namespace Ellipsoid

theorem sphere_value : R 1 1 1 = 2 := by
  let f : ℝ → ℝ := fun t => t+1
  have hf : MonotoneOn f (Ioi 0) := fun _ _ _ _ h => add_le_add_left h 1
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt f 1 (Ioi 0) t :=
    fun t _ => ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt
  have him : f '' Ioi 0 = Ioi 1 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mem_Ioi.mpr (lt_add_of_pos_left 1 (mem_Ioi.mp ht))
    · intro hu
      exact ⟨u-1, mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hu)), sub_add_cancel u 1⟩
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn (f' := fun _ => 1)
    measurableSet_Ioi hd hf (fun t : ℝ => t^(-(1+1/2:ℝ)))
  rw [him, integral_Ioi_rpow_of_lt (by norm_num : -(1+1/2:ℝ) < -1) one_pos,
    one_rpow] at h
  calc
    _ = ∫ t in Ioi (0:ℝ), (t+1)^(-(1+1/2:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hp : 0 < t+1 := by have := mem_Ioi.mp ht; positivity
      dsimp only
      rw [kernel, Real.sqrt_mul (mul_pos hp hp).le, Real.sqrt_mul hp.le, ← sq,
        Real.sq_sqrt hp.le, Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one,
        ← Real.sqrt_eq_rpow, one_div]
    _ = 2 := by
      simp only [one_smul, f] at h
      rw [← h]
      norm_num

private lemma am_two (u : ℝ) (hu : 0 < u) : 3 ≤ 2*u+(u⁻¹)^2 := by
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ 2*u+1 by positivity)]

private lemma sphere_strict {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    kernel (a^2) (b^2) (((a*b)⁻¹)^2) t < kernel 1 1 1 t := by
  have hb := ha.trans hab
  have hp : 0 < a*b := mul_pos ha hb
  have hc : 0 < (a*b)⁻¹ := inv_pos.mpr hp
  have h0 : (a*b)^2*((a*b)⁻¹)^2 = 1 := by field_simp
  have hi : (a*b)*((a*b)⁻¹)^2 = (a*b)⁻¹ := by field_simp
  have h1 : 3 < a^2+b^2+((a*b)⁻¹)^2 := by
    nlinarith only [am_two _ hp, sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne)]
  have h2 : 3 < (a*b)^2+((a*b)⁻¹)^2*(a^2+b^2) := by
    have h := am_two _ hc
    rw [inv_inv] at h
    nlinarith only [h,hi,mul_pos (pow_pos hc 2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne))]
  unfold kernel
  apply one_div_lt_one_div_of_lt (by positivity)
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith only [h0, mul_pos (sub_pos.mpr h1) (pow_pos ht 2),mul_pos (sub_pos.mpr h2) ht]

theorem gravity_below_sphere {x : Plane} (hx : x ∈ U) : grav x < 2 := by
  have ha := hx.1
  have hb := ha.trans hx.2
  let g := kernel (x.1^2) (x.2^2) (((x.1*x.2)⁻¹)^2)
  have hi : IntegrableOn g (Ioi 0) := kernel_integrable (by positivity) (by positivity)
    (by positivity)
  have hs := kernel_integrable one_pos one_pos one_pos
  have hpos : ∀ t ∈ Ioi 0, 0 < (kernel 1 1 1 - g) t :=
    fun _ ht => sub_pos.mpr (sphere_strict ha hx.2 (mem_Ioi.mp ht))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (kernel 1 1 1 - g) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos t ht).le
  have h : 0 < ∫ t in Ioi (0:ℝ), (kernel 1 1 1 - g) t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae hn (hs.sub hi)).mpr ?_
    have hsub : Ioi 0 ⊆ Function.support (kernel 1 1 1 - g) :=
      fun t ht => (hpos t ht).ne'
    rw [inter_eq_self_of_subset_right hsub]
    exact isOpen_Ioi.measure_pos volume nonempty_Ioi
  simp only [Pi.sub_apply] at h
  rw [integral_sub hs hi] at h
  rw [← sphere_value]
  exact sub_pos.mp h

theorem gap_at_stationary {A B : ℝ} (hB : 0 ≤ B) {x : Plane} (hx : x ∈ U)
    (hs : stationary A B x) : A/2 < (x.2-x.1)^2 := by
  have hd := sub_pos.mpr hx.2
  have hk : A/(x.2-x.1)^2 ≤ kin A B x := le_add_of_nonneg_right (by positivity)
  obtain ⟨he,hj⟩ := virial hx hs
  have h : A/(x.2-x.1)^2 < 2 := by linarith only [hk, he, hj, gravity_below_sphere hx]
  linarith only [(div_lt_iff₀ (pow_pos hd 2)).mp h]

theorem concave_log_gravity : ConcaveOn ℝ H (fun v => log (grav (axes v))) := by
  refine ⟨convex_H, ?_⟩
  intro x hx y hy a b ha hb hab
  let g := fun v : Plane => log (grav (axes v))
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • (y-x) ∈ H := by
    have h := convex_H hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [show x + t • (y-x) = (1-t) • x + t • y by module]
    exact h
  have smooth (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 2 g (x + t • (y-x)) := by
    have hw := mem t ht
    exact ((grav_smooth (axes_mem hw)).comp _ (axes_smooth hw)).log
      (grav_pos integralLaws (axes_mem hw)).ne'
  have sc : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun t : ℝ => g (x + t • (y-x))) := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc 0 1)
    · exact fun t ht => ((line_smooth (smooth t ht)).differentiableAt
        (by norm_num)).differentiableWithinAt
    · exact fun t ht => (diff_deriv (line_smooth (smooth t ht))).differentiableWithinAt
    · intro t ht
      exact (line_second (smooth t ht)).trans_le (CMean.log_curvature_imaginary (mem t ht) _)
  have e : x + b • (y-x) = a • x + b • y := by
    rw [show a = 1-b from by linarith]
    module
  have h := sc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_smul,one_smul,add_zero,zero_add,
    add_sub_cancel,add_sub_cancel_left,e,g] using h

end Ellipsoid

#print axioms Ellipsoid.sphere_value
#print axioms Ellipsoid.gravity_below_sphere
#print axioms Ellipsoid.gap_at_stationary
#print axioms Ellipsoid.concave_log_gravity
