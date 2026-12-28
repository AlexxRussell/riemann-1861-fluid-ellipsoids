module

public import Ellipsoids.Coordinates

@[expose] public section

/-! At a critical point the second derivative pulls back by congruence. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

set_option maxHeartbeats 800000 in
theorem second_comp_critical {f : Plane → ℝ} {g : Plane → Plane} {w : Plane}
    (hf : ContDiffAt ℝ 2 f (g w)) (hg : ContDiffAt ℝ 2 g w)
    (hs : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) (g w)) (d : Plane) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) w d d =
    fderiv ℝ (fderiv ℝ f) (g w) (fderiv ℝ g w d) (fderiv ℝ g w d) := by
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 w]
      (fun v => ((fderiv ℝ f ∘ g) v).comp (fderiv ℝ g v)) := by
    filter_upwards [hg.eventually (by simp),
      hg.continuousAt.eventually (hf.eventually (by simp))] with v hv hu
    exact fderiv_comp v (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hchain := (hdf.hasFDerivAt.comp w (hg.differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    hdg.hasFDerivAt
  rw [he.fderiv_eq, hchain.fderiv]
  simp [hs.fderiv]

theorem left_inverse_tangent {x : Plane} (hx : x ∈ U) (d : Plane) :
    fderiv ℝ axes (chart x) (fderiv ℝ chart x d) = d := by
  have he : (axes ∘ chart) =ᶠ[𝓝 x] id := by
    filter_upwards [open_U.mem_nhds hx] with v hv
    exact axes_chart hv
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((axes_smooth (chart_mem hx)).differentiableAt (by norm_num))
    ((chart_smooth hx).differentiableAt (by norm_num)), fderiv_id] at h
  exact DFunLike.congr_fun h d

theorem hessian_from_chart {f : Plane → ℝ} {x : Plane} (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f x) (hs : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x)
    (hp : positiveHessian (f ∘ axes) (chart x)) : positiveHessian f x := by
  intro d hd
  have hd' : fderiv ℝ chart x d ≠ 0 := by
    intro he
    exact hd (by simpa [he] using (left_inverse_tangent hx d).symm)
  have hf' : ContDiffAt ℝ 2 f (axes (chart x)) := by rwa [axes_chart hx]
  have hs' : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) (axes (chart x)) := by rwa [axes_chart hx]
  have h := hp _ hd'
  rw [second_comp_critical hf' (axes_smooth (chart_mem hx)) hs',
    left_inverse_tangent hx, axes_chart hx] at h
  exact h

end Ellipsoid
