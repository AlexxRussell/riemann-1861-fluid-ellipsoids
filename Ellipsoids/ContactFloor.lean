module

public import Ellipsoids.Energy
public import Ellipsoids.Rotation

@[expose] public section

/-! Transport a lower quadratic bound through the fixed-level comparison. -/
noncomputable section
open Set Real Filter Topology
namespace Ellipsoid

private lemma log_floor {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hp : 0 < f 0) (he : f 0 = g 0) (hs : deriv (fun t => f t - g t) 0 = 0)
    (hw : deriv (deriv (fun t => log (g t))) 0 ≤ 0) :
    f 0 * deriv (deriv (fun t => log (f t))) 0 ≤ deriv (deriv (fun t => f t - g t)) 0 := by
  have hq := hp.trans_eq he
  rw [deriv_fun_sub (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    sub_eq_zero] at hs
  rw [second_log hg hq] at hw
  have hw' := (div_le_iff₀ (pow_pos hq 2)).mp hw
  rw [zero_mul] at hw'
  rw [second_log hf hp,second_sub hf hg,hs,he]
  field_simp
  linarith only [hw']

lemma Level.lower_at_contact {f g : Plane → ℝ} (L : Level f g) {x : Plane} (hx : x ∈ H)
    (he : f x = g x) (hs : HasFDerivAt (fun y => f y - g y) (0 : Plane →L[ℝ] ℝ) x)
    (d : Plane) :
    f x * fderiv ℝ (fderiv ℝ (fun y => log (f y))) x d d ≤
      fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x d d := by
  have ht : x + (0:ℝ) • d ∈ H := by simpa
  have hdiff : deriv (fun t : ℝ => f (x+t • d) - g (x+t • d)) 0 = 0 := by
    have h0 : DifferentiableAt ℝ (fun y => f y - g y) (x + (0:ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hs.differentiableAt
    simpa only [zero_smul, add_zero, hs.fderiv, zero_apply] using
      (h0.deriv_comp_add_smul (x := x) (y := d) (t := (0:ℝ)))
  have hw := L.weak hx d
  rw [← line_second_zero d ((L.sg _ hx).log (L.pg _ hx).ne')] at hw
  have hl := log_floor (line_smooth (d := d) (L.sf _ ht)) (line_smooth (d := d) (L.sg _ ht))
    (L.pf _ ht) (by simpa only [zero_smul,add_zero]) hdiff hw
  rw [← line_second_zero d ((L.sf _ hx).log (L.pf _ hx).ne'),
    ← line_second_zero d ((L.sf _ hx).sub (L.sg _ hx))]
  simpa only [zero_smul,add_zero] using hl

private lemma ambient_hessian (L : AnalysisLaws) {x : Plane} {A B : ℝ} (h : ℝ)
    (hx : x ∈ U) (hs : stationary A B x) (d : Plane) :
    fderiv ℝ (fderiv ℝ (fun v => upper A B h v - lower v)) (chart x)
      (fderiv ℝ chart x d) (fderiv ℝ chart x d) =
    fderiv ℝ (fderiv ℝ (energy A B)) x d d := by
  have hw := chart_mem hx
  have he : (fun v => upper A B h v - lower v) =ᶠ[𝓝 (chart x)]
      (fun v => (energy A B ∘ axes) v + h) := by
    filter_upwards [open_H.mem_nhds hw] with v hv
    exact shifted_eq hv A B h
  have hd : fderiv ℝ (fun v => upper A B h v - lower v) =ᶠ[𝓝 (chart x)]
      fderiv ℝ (energy A B ∘ axes) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with v hv
    rw [hv, fderiv_add_const]
  have hf' : ContDiffAt ℝ 2 (energy A B) (axes (chart x)) := by
    rw [axes_chart hx]
    exact smooth_energy L A B hx
  have hs' : HasFDerivAt (energy A B) (0 : Plane →L[ℝ] ℝ) (axes (chart x)) := by
    rwa [axes_chart hx]
  rw [hd.fderiv_eq, second_comp_critical hf' (axes_smooth hw) hs',left_inverse_tangent hx,
    axes_chart hx]

theorem ambient_floor (L : AnalysisLaws) {x : Plane} {A B : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hx : x ∈ U) (hs : stationary A B x)
    (hn : energy A B x < 0) (v : Plane) :
    let w := chart x
    let d := fderiv ℝ chart x v
    let k := kin A B x
    let h := -energy A B x
    kappa A w * (stretch d)^2 + h/((k+h)*k) * (rate k (coupling A w) d)^2 ≤
      fderiv ℝ (fderiv ℝ (energy A B)) x v v := by
  let h := -energy A B x
  have hh : 0 < h := neg_pos.mpr hn
  have hw := chart_mem hx
  have he : upper A B h (chart x) = lower (chart x) := by
    rw [← sub_eq_zero, shifted_eq hw, Function.comp_apply, axes_chart hx]
    exact add_neg_cancel _
  have hl := shape_level L hA hB hh
  have hp := hl.lower_at_contact hw he (critical_in_chart hx hs h) (fderiv ℝ chart x v)
  rw [ambient_hessian L h hx hs v] at hp
  have hm := (rot_floor hA hB hh hw (fderiv ℝ chart x v)).trans hp
  rw [rot_chart A B hx] at hm
  exact hm

end Ellipsoid
