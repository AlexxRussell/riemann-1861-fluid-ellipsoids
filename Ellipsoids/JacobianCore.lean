module

public import Ellipsoids.Parameter

@[expose] public section

/-! Orientation of the parameter map from the actual second variation. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

abbrev Form := Plane →L[ℝ] Plane →L[ℝ] ℝ

def detForm (M : Form) : ℝ := M e₁ e₁ * M e₂ e₂ - M e₁ e₂ * M e₂ e₁

def detPlane (L : Plane →L[ℝ] Plane) : ℝ :=
  (L e₁).1 * (L e₂).2 - (L e₂).1 * (L e₁).2

theorem detForm_pos {M : Form} (hp : ∀ v : Plane, v ≠ 0 → 0 < M v v) :
    0 < detForm M := by
  have hh := hp e₁ (by simp [e₁])
  let v := (-M e₂ e₁) • e₁ + (M e₁ e₁) • e₂
  have hn : v ≠ 0 := by
    intro hz
    have h2 : v.2 = M e₁ e₁ := by simp [v, e₁, e₂]
    rw [hz] at h2
    exact hh.ne h2
  have hid : M v v = M e₁ e₁ * detForm M := by
    simp only [v, detForm, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  exact pos_of_mul_pos_right ((hp v hn).trans_eq hid) hh.le

private lemma parameter_identity {A B : ℝ} {x : Plane} (hx : x ∈ U)
    (he : DifferentiableAt ℝ (energy A B) x) :
    phi x =
    (A + (x.2-x.1)^3/4 * fderiv ℝ (energy A B) x (e₂-e₁),
     B + (x.2+x.1)^3/4 * fderiv ℝ (energy A B) x (e₂+e₁)) := by
  obtain ⟨h₁,h₂⟩ := gradient hx he
  rw [map_sub, map_add, h₁, h₂]
  have hd := (sub_pos.mpr hx.2).ne'
  have hs := (add_pos (hx.1.trans hx.2) hx.1).ne'
  unfold phi
  congr 1 <;> field_simp <;> ring

/-- Differentiate a product with the gradient at a zero of the gradient. -/
private lemma product_grad {f g : Plane → ℝ} {x : Plane} (a : ℝ) (v : Plane)
    (hf : ContDiffAt ℝ 2 f x) (hs : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x)
    (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun z => a + g z * fderiv ℝ f z v)
      (g x • (fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have h := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have h' := (hg.hasFDerivAt.fun_mul h).const_add a
  simpa [hs.fderiv] using h'

lemma jacobian_at {A B : ℝ} {x : Plane} (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 (energy A B) x) (hs : stationary A B x) :
    DifferentiableAt ℝ phi x ∧
      detPlane (fderiv ℝ phi x) = -((x.2-x.1)^3 * (x.2+x.1)^3 / 8) *
        detForm (fderiv ℝ (fderiv ℝ (energy A B)) x) := by
  have h₁ := product_grad (g := fun v => (v.2-v.1)^3/4) A (e₂-e₁) hf hs (by fun_prop)
  have h₂ := product_grad (g := fun v => (v.2+v.1)^3/4) B (e₂+e₁) hf hs (by fun_prop)
  have h := (h₁.prodMk h₂).congr_of_eventuallyEq (f₁ := phi) (by
    filter_upwards [open_U.mem_nhds hx, hf.eventually (by simp)] with y hy hd
    exact parameter_identity hy (hd.differentiableAt (by norm_num)))
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp [detPlane, detForm, map_sub, map_add]
  ring

end Ellipsoid
