module

public import Ellipsoids.Force
public import Ellipsoids.Coordinates

@[expose] public section

/-! Solving both first variation equations for the prescribed constants. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

def phi (x : Plane) : Plane :=
  ((x.2 - x.1)^3 * (force x.2 x.1 - force x.1 x.2) / 2,
   (x.2 + x.1)^3 * (force x.2 x.1 + force x.1 x.2) / 2)

def parameters : Set Plane := {q | 0 < q.1 ∧ 0 ≤ q.2}

def D : Set Plane := {x | x ∈ U ∧ phi x ∈ parameters}

def e₁ : Plane := (1,0)
def e₂ : Plane := (0,1)

lemma split_plane (x : Plane) : x = x.1 • e₁ + x.2 • e₂ := by
  ext <;> simp [e₁,e₂]

lemma clm_eq_zero {f : Plane →L[ℝ] ℝ} : f = 0 ↔ f e₁ = 0 ∧ f e₂ = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    apply ContinuousLinearMap.ext
    intro x
    rw [split_plane x, map_add, map_smul, map_smul, h₁, h₂, smul_zero, smul_zero, add_zero]
    rfl

private lemma kinetic_term {f : ℝ → ℝ} {x r : ℝ} (A : ℝ)
    (hf : HasDerivAt f r x) (hn : f x ≠ 0) :
    HasDerivAt (fun a => A / (f a)^2) (-2 * r * (A / (f x)^3)) x := by
  refine ((hasDerivAt_const x A).fun_div (hf.pow 2) (pow_ne_zero _ hn)).congr_deriv ?_
  norm_num
  field_simp

lemma gradient {A B : ℝ} {x : Plane} (hx : x ∈ U)
    (he : DifferentiableAt ℝ (energy A B) x) :
    fderiv ℝ (energy A B) x e₁ =
      2 * (A / (x.2-x.1)^3 - B / (x.2+x.1)^3 + force x.1 x.2) ∧
    fderiv ℝ (energy A B) x e₂ =
      2 * (- (A / (x.2-x.1)^3) - B / (x.2+x.1)^3 + force x.2 x.1) := by
  rcases x with ⟨a,b⟩
  change 0 < a ∧ a < b at hx
  have ha := hx.1
  have hb := ha.trans hx.2
  have hd := (sub_pos.mpr hx.2).ne'
  have hs := (add_pos hb ha).ne'
  constructor
  · have h := he.hasFDerivAt.comp_hasDerivAt_of_eq a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b)) rfl
    have hk := (kinetic_term A ((hasDerivAt_id' a).const_sub b) hd).fun_add
      (kinetic_term B ((hasDerivAt_id' a).const_add b) hs)
    have hp := hk.fun_sub ((grav_first ha hb).const_mul 2)
    refine (h.unique hp).trans ?_
    ring
  · have h := he.hasFDerivAt.comp_hasDerivAt_of_eq b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b)) rfl
    have hk := (kinetic_term A ((hasDerivAt_id' b).sub_const a) hd).fun_add
      (kinetic_term B ((hasDerivAt_id' b).add_const a) hs)
    have hp := hk.fun_sub ((grav_second ha hb).const_mul 2)
    refine (h.unique hp).trans ?_
    ring

theorem stationary_iff_phi_of_diff {A B : ℝ} {x : Plane} (hx : x ∈ U)
    (he : DifferentiableAt ℝ (energy A B) x) :
    stationary A B x ↔ phi x = (A,B) := by
  have hd := pow_pos (sub_pos.mpr hx.2) 3
  have hs := pow_pos (add_pos (hx.1.trans hx.2) hx.1) 3
  have hh : stationary A B x ↔ fderiv ℝ (energy A B) x = 0 :=
    ⟨fun h => h.fderiv, fun h => by unfold stationary; rw [← h]; exact he.hasFDerivAt⟩
  obtain ⟨h₁,h₂⟩ := gradient hx he
  rw [hh, clm_eq_zero, h₁, h₂, Prod.ext_iff]
  simp only [phi]
  constructor
  · rintro ⟨h,k⟩
    constructor
    · have hc : (force x.2 x.1 - force x.1 x.2) / 2 = A / (x.2-x.1)^3 := by linarith
      rw [mul_div_assoc, hc, mul_div_cancel₀ _ hd.ne']
    · have hc : (force x.2 x.1 + force x.1 x.2) / 2 = B / (x.2+x.1)^3 := by linarith
      rw [mul_div_assoc, hc, mul_div_cancel₀ _ hs.ne']
  · rintro ⟨rfl,rfl⟩
    rw [mul_div_assoc _ _ (2 : ℝ), mul_div_cancel_left₀ _ hd.ne',
      mul_div_assoc _ _ (2 : ℝ), mul_div_cancel_left₀ _ hs.ne']
    constructor <;> ring

end Ellipsoid
