module

public import Ellipsoids.Harmonic
public import Ellipsoids.ComplexCheck

@[expose] public section

/-!
For the continuation argument one can also obtain local regularity entirely
from imaginary displacements. This route does not use log concavity from
real midpoints or global minimization in the ordered real chamber.
-/
noncomputable section
open Real Set Filter Topology

namespace Ellipsoid.CMean

private lemma lower_curvature {w : Plane} (hw : w ∈ H) (d : Plane) :
    fderiv ℝ (fderiv ℝ (fun v => log (lower v))) w d d ≤ 0 := by
  have he : (fun v => log (lower v)) =ᶠ[𝓝 w]
      (fun v => log (grav (axes v)) + log 2) := by
    filter_upwards [open_H.mem_nhds hw] with v hv
    rw [lower, log_mul (by norm_num : (2:ℝ) ≠ 0) (grav_pos integralLaws (axes_mem hv)).ne',
      add_comm]
  have hd : fderiv ℝ (fun v => log (lower v)) =ᶠ[𝓝 w]
      fderiv ℝ (fun v => log (grav (axes v))) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with v hv
    rw [hv, fderiv_add_const]
  rw [hd.fderiv_eq]
  exact log_curvature_imaginary hw d

private lemma local_contact {f g : Plane → ℝ} {w : Plane}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w)
    (hp : 0 < f w) (he : f w = g w)
    (hs : HasFDerivAt (fun y => f y - g y) (0 : Plane →L[ℝ] ℝ) w)
    (hc : positiveHessian (fun z => log (f z)) w)
    (hw : ∀ d : Plane, fderiv ℝ (fderiv ℝ (fun z => log (g z))) w d d ≤ 0) :
    positiveHessian (fun y => f y - g y) w := by
  intro d hd
  have hdiff : deriv (fun t : ℝ => f (w+t • d) - g (w+t • d)) 0 = 0 := by
    have h0 : DifferentiableAt ℝ (fun y => f y - g y) (w + (0:ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hs.differentiableAt
    simpa only [zero_smul, add_zero, hs.fderiv, zero_apply] using
      (h0.deriv_comp_add_smul (x := w) (y := d) (t := (0:ℝ)))
  have hft : ContDiffAt ℝ 2 f (w + (0:ℝ) • d) := by simpa
  have hgt : ContDiffAt ℝ 2 g (w + (0:ℝ) • d) := by simpa
  have hpt : 0 < f (w + (0:ℝ) • d) := by simpa
  have het : f (w + (0:ℝ) • d) = g (w + (0:ℝ) • d) := by simpa
  rw [← line_second_zero d (hf.sub hg)]
  apply (log_contact (line_smooth hft) (line_smooth hgt) hpt het hdiff ?_).2
  have hfl := hft.log hpt.ne'
  have hgl := hgt.log (hpt.trans_eq het).ne'
  rw [second_sub (line_smooth hfl) (line_smooth hgl), line_second hfl, line_second hgl,
    zero_smul, add_zero]
  exact sub_pos.mpr (lt_of_le_of_lt (hw d) (hc d hd))

theorem shape_hessian_imaginary {x : Plane} (hx : x ∈ D) :
    positiveHessian (energy (phi x).1 (phi x).2) x := by
  let A := (phi x).1
  let B := (phi x).2
  let h := -energy A B x
  have hs : stationary A B x := stationary_phi hx.1
  have hh : 0 < h := neg_pos.mpr (stationary_neg_aux hx.1 hs (grav_pos integralLaws hx.1)
    (grav_scale_lower integralLaws x hx.1))
  have hw := chart_mem hx.1
  have he : upper A B h (chart x) = lower (chart x) := by
    rw [← sub_eq_zero, shifted_eq hw, Function.comp_apply, axes_chart hx.1]
    exact add_neg_cancel _
  apply hessian_from_chart hx.1 (smooth_energy analysisLaws A B hx.1) hs
  apply shift_curvature (h := h) hw
  exact local_contact ((rot_smooth A B hw).add contDiffAt_const)
    (contDiffAt_const.mul ((grav_smooth (axes_mem hw)).comp _ (axes_smooth hw)))
    (add_pos (rot_pos hx.2.1 hx.2.2 hw) hh) he (critical_in_chart hx.1 hs h)
    (rot_curvature hx.2.1 hx.2.2 hh hw) (lower_curvature hw)

theorem regular_imaginary : Germs.regular := by
  intro x hx
  have ha := hx.1.1
  have hb := ha.trans hx.1.2
  have hd := sub_pos.mpr hx.1.2
  obtain ⟨hf, he⟩ := jacobian_at hx.1 (smooth_energy analysisLaws _ _ hx.1) (stationary_phi hx.1)
  refine ⟨hf, ?_⟩
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (detForm_pos (shape_hessian_imaginary hx))

/-- A global count using holomorphic duplication, a fourth-power chart and continuation. -/
theorem count_via_complex_analysis : BijOn phi D parameters :=
  Germs.count_by_continuation regular_imaginary

end Ellipsoid.CMean

#print axioms Ellipsoid.CMean.shape_hessian_imaginary
#print axioms Ellipsoid.CMean.regular_imaginary
#print axioms Ellipsoid.CMean.count_via_complex_analysis
