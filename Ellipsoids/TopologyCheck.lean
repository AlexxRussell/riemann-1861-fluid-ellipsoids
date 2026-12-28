module

public import Ellipsoids.Series

@[expose] public section

/-!
The real parameter map is a homeomorphism in the relative topology.
This also gives path connectedness and compact preimages at B = 0.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

lemma ordered_phi {x : Plane} (hx : x ∈ D) : ordered (phi x) = x :=
  real_continuation.2.1 (solution hx.2).1 hx (solution hx.2).2

def parameter_homeomorphism : D ≃ₜ parameters where
  toFun x := ⟨phi x.val,x.property.2⟩
  invFun p := ⟨ordered p.val,(solution p.property).1⟩
  left_inv x := Subtype.ext (ordered_phi x.property)
  right_inv p := Subtype.ext (solution p.property).2
  continuous_toFun := by
    have hc : ContinuousOn phi D :=
      fun _ hx => (phi_smooth hx.1.1 (hx.1.1.trans hx.1.2)).continuousAt.continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp ordered_continuous).subtype_mk _

theorem global_homeomorphism :
    ∃ e : D ≃ₜ parameters, ∀ x : D, (e x).val = phi x.val :=
  ⟨parameter_homeomorphism,fun _ => rfl⟩

/-- At every target, including the edge, the inverse is the restriction
of a complex differentiable inverse on an ambient neighborhood. -/
theorem inverse_extension {q : Plane} (hq : q ∈ parameters) :
    ∃ j : Axes → Axes, ContDiffAt ℂ 1 j (realPair q) ∧
      (∀ᶠ z in 𝓝 (realPair q), cPhi (j z) = z) ∧
      ∀ᶠ p in 𝓝[parameters] q, j (realPair p) = realPair (ordered p) := by
  obtain ⟨hd,he⟩ := solution hq
  obtain ⟨_,j,hj,hl,hr⟩ := complex_inverse hd
  rw [real_cPhi,he] at hj hr
  refine ⟨j,hj,hr,?_⟩
  have hu := realPair_cont.continuousAt.tendsto.comp (ordered_continuous _ hq).tendsto
  filter_upwards [hu.eventually hl,self_mem_nhdsWithin] with p hp hq'
  simpa only [Function.comp_apply, real_cPhi,(solution hq').2] using hp

theorem preimage_via_ordered {K : Set Plane} (hk : K ⊆ parameters) :
    {x | x ∈ D ∧ phi x ∈ K} = ordered '' K := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨phi x,he,ordered_phi hx⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(solution (hk hq)).1, (solution (hk hq)).2.symm ▸ hq⟩

theorem compact_preimages {K : Set Plane} (hk : K ⊆ parameters) (hc : IsCompact K) :
    IsCompact {x | x ∈ D ∧ phi x ∈ K} := by
  rw [preimage_via_ordered hk]
  exact hc.image_of_continuousOn (ordered_continuous.mono hk)

theorem connected_domain : IsPathConnected D := by
  have hv : Convex ℝ parameters := (convex_Ioi (0:ℝ)).prod (convex_Ici (0:ℝ))
  have hn : parameters.Nonempty := ⟨_,equal_axis_anchor.2⟩
  have h := (hv.isPathConnected hn).image' ordered_continuous
  rw [← preimage_via_ordered (Subset.rfl : parameters ⊆ parameters)] at h
  have he : {x | x ∈ D ∧ phi x ∈ parameters} = D :=
    Set.ext fun _ => ⟨And.left,fun hx => ⟨hx,hx.2⟩⟩
  rwa [he] at h

end Ellipsoid.Germs

#print axioms Ellipsoid.Germs.global_homeomorphism
#print axioms Ellipsoid.Germs.inverse_extension
#print axioms Ellipsoid.Germs.compact_preimages
#print axioms Ellipsoid.Germs.connected_domain
