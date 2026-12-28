module

public import Ellipsoids.Energy
public import Ellipsoids.FreeAxes
public import Ellipsoids.Smooth
public import Ellipsoids.Rotation
public import Ellipsoids.Minimum

@[expose] public section

/-! Complete statement for the volume-normalized real energy. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

theorem analysisLaws : AnalysisLaws where
  toIntegralLaws := integralLaws
  smooth := grav_smooth
  curvature := rot_curvature

theorem minimum_exists {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ x ∈ U, energy A B x < 0 ∧ ∀ y ∈ U, energy A B x ≤ energy A B y := by
  have hc : ContinuousOn (energy A B) U :=
    fun _ hx => (smooth_energy analysisLaws A B hx).continuousAt.continuousWithinAt
  exact minimum_aux hA hB hc grav_decay (fun _ hx => grav_pos integralLaws hx)
    (grav_scale_lower integralLaws)

theorem minimum_stationary {A B : ℝ} {x : Plane} (hx : x ∈ U)
    (hm : ∀ y ∈ U, energy A B x ≤ energy A B y) : stationary A B x := by
  have hl : IsLocalMin (energy A B) x := by
    filter_upwards [open_U.mem_nhds hx] with y hy
    exact hm y hy
  have hd := ((smooth_energy analysisLaws A B hx).differentiableAt (by norm_num)).hasFDerivAt
  rw [hl.fderiv_eq_zero] at hd
  exact hd

theorem stationary_properties {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {x : Plane} (hx : x ∈ U) (hs : stationary A B x) :
    energy A B x < 0 ∧ positiveHessian (energy A B) x ∧
      ∀ y ∈ U, y ≠ x → energy A B x < energy A B y := by
  have hn := stationary_neg_aux hx hs (grav_pos integralLaws hx) (grav_scale_lower integralLaws x hx)
  exact ⟨hn, strict_minimum analysisLaws hA hB hx hs hn⟩

/-- Riemann, Art. 9. The order of the polar axis is unrestricted. -/
theorem riemann {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    (∃! x : Plane, x ∈ U ∧ stationary A B x) ∧
    ∀ x ∈ U, ContDiffAt ℝ 2 (energy A B) x ∧
      (stationary A B x → energy A B x < 0 ∧ positiveHessian (energy A B) x ∧
        ∀ y ∈ U, y ≠ x → energy A B x < energy A B y) := by
  refine ⟨?_, fun _ hx => ⟨smooth_energy analysisLaws A B hx,
    stationary_properties hA hB hx⟩⟩
  obtain ⟨x, hx, _, hm⟩ := minimum_exists hA hB
  refine ⟨x, ⟨hx, minimum_stationary hx hm⟩, ?_⟩
  rintro y ⟨hy,hs⟩
  by_contra hne
  exact (not_lt_of_ge (hm y hy)) ((stationary_properties hA hB hy hs).2.2 x hx (Ne.symm hne))

end Ellipsoid
