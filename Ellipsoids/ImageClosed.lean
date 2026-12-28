module

public import Ellipsoids.Continuation

@[expose] public section

/-!
Existence by continuation alone. One explicit real solution seeds the count.
The admissible parameters form a connected set in the relative topology,
so the boundary B = 0 is included.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

theorem equal_axis_anchor : ((1/2,4) : Plane) ∈ D := by
  have ha : 0 < (1/2:ℝ) := by norm_num
  have hb : 0 < (4:ℝ) := by norm_num
  have hf : 0 < force 4 (1/2) :=
    (force_sign hb ha (z := 1/2) (by norm_num)).1.mpr (by norm_num)
  have hz : force (1/2) 4 = 0 := by
    rw [force_radial ha (z := 1/2) (by norm_num),sub_self,zero_div,zero_mul]
  refine ⟨by norm_num [U],?_⟩
  change 0 < (phi (1/2,4)).1 ∧ 0 ≤ (phi (1/2,4)).2
  simp only [phi,hz,sub_zero,add_zero]
  constructor <;> norm_num <;> positivity

lemma B_zero_order {x : Plane} (hx : x ∈ D) (h : (phi x).2 = 0) :
    x.1 < (x.1*x.2)⁻¹ ∧ (x.1*x.2)⁻¹ < x.2 := by
  have ha := hx.1.1
  have hb := ha.trans hx.1.2
  have hcb : (x.1*x.2)⁻¹ < x.2 := upper_axis ha hx.1.2 hx.2.1 hx.2.2 rfl
  have hp := (force_sign hb ha (congrArg Inv.inv (mul_comm x.2 x.1))).1.mpr hcb
  have hs := pow_pos (add_pos hb ha) 3
  have hs' : force x.2 x.1 + force x.1 x.2 = 0 := by
    change (x.2+x.1)^3 * (force x.2 x.1 + force x.1 x.2) / 2 = 0 at h
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right two_ne_zero)).resolve_left hs.ne'
  exact ⟨(force_sign ha hb rfl).2.mp (by linarith),hcb⟩

private def covered : Set parameters := {q | ∃ x ∈ D, phi x = (q : Plane)}

private lemma covered_closed : IsClosed covered := by
  apply IsSeqClosed.isClosed
  intro f q hf hq
  choose X hd he using fun n => show ∃ x ∈ D, phi x = (f n : Plane) from hf n
  have hl : Tendsto (phi ∘ X) atTop (𝓝 (q : Plane)) :=
    (continuous_subtypeVal.continuousAt.tendsto.comp hq).congr'
      (Eventually.of_forall fun n => (he n).symm)
  obtain ⟨x,_,_,_,ha,hab,hx,_⟩ := compact_lift hd hl
  have hne : x.1 ≠ x.2 := by
    intro h
    have heq : (phi x).1 = 0 := by simp [phi,h]
    rw [hx] at heq
    exact q.property.1.ne' heq
  exact ⟨x, ⟨⟨ha, hab.lt_of_ne hne⟩, by rw [hx]; exact q.property⟩, hx⟩

private lemma covered_open (h : regular) : IsOpen covered := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨x,hx,he⟩
  have ho := maps_near h hx (open_U.mem_nhds hx.1)
  rw [he] at ho
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds ho] with p hp
  obtain ⟨y,hy,he'⟩ := hp
  exact ⟨y,⟨hy,by rw [he']; exact p.property⟩,he'⟩

theorem continuation_surjective (h : regular) : SurjOn phi D parameters := by
  have hc : Convex ℝ parameters :=
    (convex_Ioi (0:ℝ)).prod (convex_Ici (0:ℝ))
  let _ : PreconnectedSpace parameters := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have he : IsClopen covered := ⟨covered_closed, covered_open h⟩
  have hu := he.eq_univ ⟨⟨_,equal_axis_anchor.2⟩, _,equal_axis_anchor,rfl⟩
  intro q hq
  have hm : (⟨q,hq⟩ : parameters) ∈ covered := by rw [hu]; exact mem_univ _
  exact hm

theorem count_by_continuation (h : regular) : BijOn phi D parameters :=
  ⟨fun _ hx => hx.2, continuation_injective h, continuation_surjective h⟩

end Ellipsoid.Germs
