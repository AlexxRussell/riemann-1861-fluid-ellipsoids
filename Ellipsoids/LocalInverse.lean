module

public import Ellipsoids.Shapes

@[expose] public section

/-! A local inverse over the complex numbers, with actual inverse identities on neighborhoods. -/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

abbrev PairC := ℂ × ℂ

def invertibleGerm (f : PairC → PairC) (p : PairC) : Prop :=
  ContDiffAt ℂ 1 f p ∧
    ∃ g : PairC → PairC, ContDiffAt ℂ 1 g (f p) ∧
      (∀ᶠ z in 𝓝 p, g (f z) = z) ∧ (∀ᶠ z in 𝓝 (f p), f (g z) = z)

def detC (L : PairC →L[ℂ] PairC) :=
  (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2

private lemma zero_of_det {L : PairC →L[ℂ] PairC} (hd : detC L ≠ 0) {v : PairC}
    (hv : L v = 0) : v = 0 := by
  have hw : v.1 • L (1,0) + v.2 • L (0,1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add,
      show v.1 • ((1,0) : PairC) + v.2 • ((0,1) : PairC) = v by ext <;> simp]
    exact hv
  have ha := congrArg Prod.fst hw
  have hb := congrArg Prod.snd hw
  change v.1 * (L (1,0)).1 + v.2 * (L (0,1)).1 = 0 at ha
  change v.1 * (L (1,0)).2 + v.2 * (L (0,1)).2 = 0 at hb
  apply Prod.ext
  · change v.1 = 0
    refine (mul_eq_zero.mp (show detC L * v.1 = 0 from ?_)).resolve_left hd
    unfold detC
    linear_combination (L (0,1)).2 * ha - (L (0,1)).1 * hb
  · change v.2 = 0
    refine (mul_eq_zero.mp (show detC L * v.2 = 0 from ?_)).resolve_left hd
    unfold detC
    linear_combination (L (1,0)).1 * hb - (L (1,0)).2 * ha

theorem local_inverse {f : PairC → PairC} {p : PairC} (hf : ContDiffAt ℂ 1 f p)
    (hk : ∀ v, fderiv ℂ f p v = 0 → v = 0) : invertibleGerm f p := by
  let L := fderiv ℂ f p
  have hker : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr hk
  have hsur : LinearMap.range L.toLinearMap = ⊤ := LinearMap.ker_eq_bot_iff_range_eq_top.mp hker
  let e := ContinuousLinearEquiv.ofBijective L hker hsur
  have he : HasFDerivAt f (e : PairC →L[ℂ] PairC) p :=
    hf.differentiableAt_one.hasFDerivAt
  have h := hf.hasStrictFDerivAt he one_ne_zero
  exact ⟨hf, hf.localInverse he (by norm_num), hf.to_localInverse he (by norm_num),
    h.eventually_left_inverse, h.eventually_right_inverse⟩

theorem inverse_of_det {f : PairC → PairC} {p : PairC} (hf : ContDiffAt ℂ 1 f p)
    (hd : detC (fderiv ℂ f p) ≠ 0) : invertibleGerm f p :=
  local_inverse hf (fun _ h => zero_of_det hd h)

end Ellipsoid.Germs
