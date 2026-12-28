module

public import Ellipsoids.Potential
public import Ellipsoids.LevelComparison
public import Ellipsoids.Transport

@[expose] public section

/-! The real comparison principle for the constrained Riemann energy. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

/-- The two remaining differential inputs. Both are proved in the final assembly. -/
structure AnalysisLaws : Prop extends IntegralLaws where
  smooth : ∀ {x : Plane}, x ∈ U → ContDiffAt ℝ 2 grav x
  curvature : ∀ {A B h : ℝ}, 0 < A → 0 ≤ B → 0 < h →
    ∀ {w : Plane}, w ∈ H → positiveHessian (fun v => log (rot A B v + h)) w

lemma smooth_energy (L : AnalysisLaws) (A B : ℝ) {x : Plane} (hx : x ∈ U) :
    ContDiffAt ℝ 2 (energy A B) x :=
  (kin_smooth A B hx).sub (contDiffAt_const.mul (L.smooth hx))

def upper (A B h : ℝ) (w : Plane) := rot A B w + h
def lower (w : Plane) := 2 * grav (axes w)

lemma shape_level (L : AnalysisLaws) {A B h : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hh : 0 < h) :
    Level (upper A B h) lower := by
  have pos (w : Plane) (hw : w ∈ H) := grav_pos L.toIntegralLaws (axes_mem hw)
  refine ⟨fun w hw => (rot_smooth A B hw).add contDiffAt_const,
    fun w hw => contDiffAt_const.mul ((L.smooth (axes_mem hw)).comp w (axes_smooth hw)),
    fun _ hw => add_pos (rot_pos hA hB hw) hh,
    fun w hw => mul_pos (by norm_num) (pos w hw),
    fun _ hw => L.curvature hA hB hh hw, ?_⟩
  intro w hw d t hm hp
  have hc : center (w + (-t) • d) (w + t • d) = w := by
    ext <;> simp [center] <;> ring
  have hmid := gravity_midpoint L.toIntegralLaws hm hp
  rw [hc] at hmid
  unfold lower
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (pos _ hm).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) (pos _ hp).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) (pos _ hw).ne']
  linarith

lemma shifted_eq {w : Plane} (hw : w ∈ H) (A B h : ℝ) :
    upper A B h w - lower w = (energy A B ∘ axes) w + h := by
  simp only [upper, lower, Function.comp_apply, energy, kin_axes A B hw]
  ring

lemma critical_in_chart {A B : ℝ} {x : Plane} (hx : x ∈ U) (hs : stationary A B x)
    (h : ℝ) : HasFDerivAt (fun w => upper A B h w - lower w)
      (0 : Plane →L[ℝ] ℝ) (chart x) := by
  have hs' : HasFDerivAt (energy A B) (0 : Plane →L[ℝ] ℝ) (axes (chart x)) := by
    rw [axes_chart hx]
    exact hs
  have hcomp : HasFDerivAt (energy A B ∘ axes) (0 : Plane →L[ℝ] ℝ) (chart x) := by
    simpa using hs'.comp (chart x)
      ((axes_smooth (chart_mem hx)).differentiableAt (by norm_num)).hasFDerivAt
  apply (hcomp.add_const h).congr_of_eventuallyEq
  filter_upwards [open_H.mem_nhds (chart_mem hx)] with w hw
  exact shifted_eq hw A B h

lemma shift_curvature {A B h : ℝ} {w : Plane} (hw : w ∈ H)
    (hc : positiveHessian (fun v => upper A B h v - lower v) w) :
    positiveHessian (energy A B ∘ axes) w := by
  have he : (fun v => upper A B h v - lower v) =ᶠ[𝓝 w]
      (fun v => (energy A B ∘ axes) v + h) := by
    filter_upwards [open_H.mem_nhds hw] with v hv
    exact shifted_eq hv A B h
  have hd : fderiv ℝ (fun v => upper A B h v - lower v) =ᶠ[𝓝 w]
      fderiv ℝ (energy A B ∘ axes) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with v hv
    rw [hv, fderiv_add_const]
  intro d hn
  rw [← hd.fderiv_eq]
  exact hc d hn

/-- Every negative stationary point is strictly better than every other shape. -/
theorem strict_minimum (L : AnalysisLaws) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {x : Plane} (hx : x ∈ U) (hs : stationary A B x) (hn : energy A B x < 0) :
    positiveHessian (energy A B) x ∧
    ∀ y ∈ U, y ≠ x → energy A B x < energy A B y := by
  let h := -energy A B x
  have hh : 0 < h := neg_pos.mpr hn
  have hw := chart_mem hx
  have he : upper A B h (chart x) = lower (chart x) := by
    rw [← sub_eq_zero, shifted_eq hw, Function.comp_apply, axes_chart hx]
    exact add_neg_cancel _
  obtain ⟨hc,hm⟩ := (shape_level L hA hB hh).compare hw he (critical_in_chart hx hs h)
  refine ⟨hessian_from_chart hx (smooth_energy L A B hx) hs (shift_curvature hw hc), ?_⟩
  intro y hy hne
  have hy' : chart y ≠ chart x := by
    intro ho
    exact hne (by rw [← axes_chart hy, ho, axes_chart hx])
  have hp := sub_pos.mpr (hm _ (chart_mem hy) hy')
  rw [shifted_eq (chart_mem hy), Function.comp_apply, axes_chart hy] at hp
  exact sub_pos.mp hp

end Ellipsoid
