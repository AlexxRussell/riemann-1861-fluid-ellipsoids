module

public import Ellipsoids.Theorem
public import Ellipsoids.Parameter

@[expose] public section

/-! The full parameter map on its admissible domain, including the boundary B = 0. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

theorem stationary_iff_phi {A B : ℝ} {x : Plane} (hx : x ∈ U) :
    stationary A B x ↔ phi x = (A,B) :=
  stationary_iff_phi_of_diff hx ((smooth_energy analysisLaws A B hx).differentiableAt (by norm_num))

theorem stationary_phi {x : Plane} (hx : x ∈ U) :
    stationary (phi x).1 (phi x).2 x :=
  (stationary_iff_phi hx).mpr rfl

theorem bijection : BijOn phi D parameters := by
  refine ⟨fun _ hx => hx.2, ?_, ?_⟩
  · intro x hx y hy h
    apply (riemann hx.2.1 hx.2.2).1.unique
    · exact ⟨hx.1, stationary_phi hx.1⟩
    · exact ⟨hy.1, (stationary_iff_phi hy.1).mpr h.symm⟩
  · rintro ⟨A,B⟩ h
    obtain ⟨x, ⟨hx,hs⟩, _⟩ := (riemann h.1 h.2).1
    have he := (stationary_iff_phi hx).mp hs
    exact ⟨x, ⟨hx, by rw [he]; exact h⟩, he⟩

theorem shape_hessian {x : Plane} (hx : x ∈ D) :
    positiveHessian (energy (phi x).1 (phi x).2) x := by
  -- The local calculation only. This keeps the continuation proof independent
  -- of the comparison along segments and the preceding bijection theorem.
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
  have hl := shape_level analysisLaws hx.2.1 hx.2.2 hh
  apply hessian_from_chart hx.1 (smooth_energy analysisLaws A B hx.1) hs
  apply shift_curvature (h := h) hw
  exact fun _ hd => (hl.contact hw he (critical_in_chart hx.1 hs h) hd).2

end Ellipsoid
