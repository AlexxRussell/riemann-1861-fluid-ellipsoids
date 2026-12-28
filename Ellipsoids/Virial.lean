module

public import Ellipsoids.Force

@[expose] public section

/-! The polar moment and the strict virial identity in the volume-one chart. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Ellipsoid

def poleDensity (x y z t : ℝ) := z / (t+z) * kernel x y z t

def poleMoment (x y z : ℝ) := ∫ t in Ioi (0 : ℝ), poleDensity x y z t

lemma poleMoment_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < poleMoment x y z := by
  have hp : ∀ t ∈ Ioi (0:ℝ), 0 < poleDensity x y z t := by
    intro t ht
    change 0 < t at ht
    unfold poleDensity kernel
    positivity
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] poleDensity x y z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).le
  have hi : IntegrableOn (poleDensity x y z) (Ioi 0) := by
    refine (kernel_integrable hx hy hz).mono' ?_ ?_
    · unfold poleDensity kernel
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (hp _ ht)]
    change 0 < t at ht
    exact mul_le_of_le_one_left (by unfold kernel; positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
  refine (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr ?_
  have hs : Ioi 0 ⊆ Function.support (poleDensity x y z) := fun t ht => (hp t ht).ne'
  rw [inter_eq_self_of_subset_right hs]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

private lemma pole_derivative {x y z r t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun s => kernel x y (s*z) t)
      (-(z / (2*(t+r*z)) * kernel x y (r*z) t)) r := by
  apply reciprocal_sqrt_deriv (f := fun s => (t+x)*(t+y)*(t+s*z))
    (r := z/(2*(t+r*z)))
  · refine ((((hasDerivAt_id' r).mul_const z).const_add t).const_mul ((t+x)*(t+y))).congr_deriv ?_
    have hh : 0 < t+r*z := by positivity
    field_simp
  · positivity

private lemma pole_partial {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    HasDerivAt (fun r : ℝ => R x y (r*z)) (-(poleMoment x y z / 2)) 1 := by
  have hs : Ioo (1/2:ℝ) 2 ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hi := kernel_integrable hx hy (show 0 < 1*z by simpa)
  have hd := kernel_integrable hx hy (show 0 < z/2 by positivity)
  have res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r t => kernel x y (r*z) t)
    (F' := fun r t => -(z / (2*(t+r*z)) * kernel x y (r*z) t))
    hs (by
      filter_upwards with r
      unfold kernel
      exact Measurable.aestronglyMeasurable (by fun_prop))
    hi (by
      unfold kernel
      exact Measurable.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro r hr
      have hp : 0 < r := lt_trans (by norm_num) hr.1
      have hh : z/2 ≤ r*z := by nlinarith [hr.1]
      change 0 < t at ht
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by unfold kernel; positivity)]
      refine (mul_le_of_le_one_left (by unfold kernel; positivity)
        (show z / (2*(t+r*z)) ≤ 1 from (div_le_one (by positivity)).mpr (by linarith))).trans ?_
      unfold kernel
      apply one_div_le_one_div_of_le (by positivity)
      gcongr)
    hd (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact fun _ hr => pole_derivative hx hy hz (lt_trans (by norm_num) hr.1) (mem_Ioi.mp ht))
  refine res.2.congr_deriv ?_
  rw [integral_neg,poleMoment,← integral_div]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [one_mul,poleDensity,div_eq_mul_inv,mul_inv_rev]
  ring

private lemma scaled_grav {x : Plane} (hx : x ∈ U) {k : ℝ} (hk : 0 < k) :
    grav (k • x) =
      R (x.1^2) (x.2^2) ((k^6)⁻¹ * ((x.1*x.2)⁻¹)^2) / k := by
  have ha := hx.1
  have hb := ha.trans hx.2
  rw [← R_scale (by positivity) (by positivity) (by positivity) hk]
  simp only [grav, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
  congr 1
  field_simp

def Jpolar (x : Plane) := poleMoment (x.1^2) (x.2^2) (((x.1*x.2)⁻¹)^2)

theorem virial {A B : ℝ} {x : Plane} (hx : x ∈ U) (hs : stationary A B x) :
    kin A B x = grav x - 3 * Jpolar x ∧ 0 < Jpolar x := by
  have ha := hx.1
  have hb := ha.trans hx.2
  have hc : 0 < ((x.1*x.2)⁻¹)^2 := by positivity
  have hd : 0 < x.2-x.1 := sub_pos.mpr hx.2
  have hf : 0 < x.2+x.1 := by positivity
  have hi := hasDerivAt_id' (1:ℝ)
  have hpath : HasDerivAt (fun k : ℝ => energy A B (k • x)) 0 1 := by
    unfold stationary at hs
    exact hs.comp_hasDerivAt_of_eq 1 (hi.smul_const x) (one_smul ℝ x).symm
  have hr := (hi.pow 6).inv (by norm_num)
  have hg : HasDerivAt (fun k : ℝ => grav (k • x)) (3*Jpolar x - grav x) 1 := by
    have hp := pole_partial (pow_pos ha 2) (pow_pos hb 2) hc
    refine HasDerivAt.congr_of_eventuallyEq ?_ (by
      filter_upwards [lt_mem_nhds one_pos] with k hk
      exact scaled_grav hx hk)
    refine ((hp.comp_of_eq (1:ℝ) hr (by norm_num)).fun_div hi one_ne_zero).congr_deriv ?_
    simp only [Function.comp_apply,one_pow,div_one,mul_one,grav,Jpolar]
    norm_num
    ring
  have hk : HasDerivAt (fun k : ℝ => kin A B (k • x)) (-2*kin A B x) 1 := by
    have he : (fun k : ℝ => kin A B (k • x)) =ᶠ[𝓝 1] fun k => kin A B x / k^2 := by
      filter_upwards [lt_mem_nhds one_pos] with k hk
      simp only [kin,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_sub,← mul_add]
      field_simp
    refine (((hasDerivAt_const (1:ℝ) (kin A B x)).fun_div
      (hi.pow 2) (by norm_num)).congr_of_eventuallyEq he).congr_deriv ?_
    norm_num
    ring
  have h := hpath.unique (hk.fun_sub (hg.const_mul 2))
  exact ⟨by linarith, poleMoment_pos (pow_pos ha 2) (pow_pos hb 2) hc⟩

end Ellipsoid

#print axioms Ellipsoid.virial
