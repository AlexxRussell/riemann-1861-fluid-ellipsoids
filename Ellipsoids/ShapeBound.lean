module

public import Ellipsoids.ForceBound
public import Ellipsoids.Parameter

@[expose] public section

/-! Uniform control of all possible real preimages, before counting any of them. -/
noncomputable section
open Set Real MeasureTheory
namespace Ellipsoid

theorem upper_axis {a b A B : ℝ} (ha : 0 < a) (hab : a < b)
    (hA : 0 < A) (hB : 0 ≤ B) (h : phi (a,b) = (A,B)) :
    (a*b)⁻¹ < b := by
  have hb := ha.trans hab
  have hd := pow_pos (sub_pos.mpr hab) 3
  have hs := pow_pos (add_pos hb ha) 3
  have he : force b a = A/(b-a)^3 + B/(b+a)^3 := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp only
    rw [mul_div_assoc _ _ (2:ℝ), mul_div_cancel_left₀ _ hd.ne',
        mul_div_assoc _ _ (2:ℝ), mul_div_cancel_left₀ _ hs.ne']
    ring
  exact (force_sign hb ha (congrArg Inv.inv (mul_comm b a))).1.mp
    (he.symm ▸ add_pos_of_pos_of_nonneg (div_pos hA hd) (div_nonneg hB hs.le))

lemma one_le_max_axis {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hcb : c ≤ b) (hv : a*b*c = 1) : 1 ≤ b := by
  have hb := ha.trans hab
  by_contra! hh
  have h : a*b*c < 1*1*1 := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (hab.trans hh) hb) hc |>.trans_le
      (by gcongr; linarith)
  linarith

private lemma radial_div {x y z b : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : x ≤ b) (hy' : y ≤ b) (hz' : z ≤ b) :
    4/(15*b^4) ≤ radial x y z / x := by
  have hb := hx.trans_le hx'
  calc
    _ = 4/(15*b^3) / b := by ring
    _ ≤ _ := by
      have hp := radial_bound hx hy hz hx' hy' hz'
      have hg := (radial_pos hx hy hz).le
      gcongr

private lemma lower_b {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hcb : c < b) (hv : (a*b)⁻¹ = c) :
    (b^2-c^2)*(4/(15*b^4)) ≤ force b a := by
  have hb := ha.trans hab
  rw [force_radial hb (show (b*a)⁻¹ = c by rw [mul_comm,hv]), div_mul_eq_mul_div,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (radial_div hb ha hc le_rfl hab.le hcb.le)
    (sub_nonneg.mpr (pow_le_pow_left₀ hc.le hcb.le 2))

private lemma upper_a {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hcb : c < b) (hv : (a*b)⁻¹ = c) (hac : a ≤ c) :
    force a b ≤ (a^2-c^2)*(4/(15*b^4)) := by
  have hb := ha.trans hab
  rw [force_radial ha hv, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonpos_left (radial_div ha hb hc hab.le le_rfl hcb.le)
    (sub_nonpos.mpr (pow_le_pow_left₀ ha.le hac 2))

private lemma compact_first {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hcb : c < b) (hv : (a*b)⁻¹ = c) (hac : a ≤ c) :
    b*(1-1/b^3)^4 ≤ 60*(phi (a,b)).1 := by
  have hb := ha.trans hab
  have hd := sub_pos.mpr hab
  have h1 := lower_b ha hab hc hcb hv
  have h2 := upper_a ha hab hc hcb hv hac
  have h3 : (b^2-a^2)*(4/(15*b^4)) ≤ force b a - force a b := by linarith
  have h4 : b^2-a*c ≤ b^2-a^2 := by nlinarith
  have h5 : 0 ≤ b^2-a*c := by nlinarith [mul_lt_mul_of_pos_left hcb ha]
  have h6 : (b+a)^3 ≤ 8*b^3 := by
    rw [show 8*b^3 = (2*b)^3 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h7 : 0 < (b-a)^3*(b^2-a^2) := mul_pos (pow_pos hd _) (sub_pos.mpr
    ((sq_lt_sq₀ ha.le hb.le).mpr hab))
  calc
    b*(1-1/b^3)^4 = (b^2-a*c)^4/b^7 := by rw [← hv]; field_simp
    _ ≤ (b^2-a^2)^4/b^7 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ h5 h4 _) (by positivity)
    _ = (b+a)^3*((b-a)^3*(b^2-a^2))/b^7 := by ring
    _ ≤ 8*b^3*((b-a)^3*(b^2-a^2))/b^7 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h6 h7.le) (by positivity)
    _ = 60*((b-a)^3*((b^2-a^2)*(4/(15*b^4)))/2) := by field_simp; ring
    _ ≤ 60*(phi (a,b)).1 := by
      simp only [phi]
      gcongr

private lemma compact_second {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hcb : c < b) (hv : (a*b)⁻¹ = c) (hca : c ≤ a) (hb1 : 1 ≤ b) :
    b*(1-1/b^3)^4 ≤ 15*(phi (a,b)).2/2 := by
  have hb := ha.trans hab
  have h1 := lower_b ha hab hc hcb hv
  have h2 : 0 ≤ force a b := not_lt.mp (fun h => (not_lt.mpr hca) ((force_sign ha hb hv).2.mp h))
  have h3 : (b^2-c^2)*(4/(15*b^4)) ≤ force b a + force a b := by linarith
  have h4 : 0 ≤ 1-1/b^3 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ hb1))
  have ht := sub_pos.mpr ((sq_lt_sq₀ hc.le hb.le).mpr hcb)
  calc
    b*(1-1/b^3)^4 ≤ b*(1-1/b^3) := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one h4 (sub_le_self _ (by positivity)) (by norm_num)) hb.le
    _ = (b^2-a*c)/b := by rw [← hv]; field_simp
    _ ≤ (b^2-c^2)/b := div_le_div_of_nonneg_right (by nlinarith) hb.le
    _ = 15*(b^3*((b^2-c^2)*(4/(15*b^4)))/2)/2 := by field_simp; ring
    _ ≤ 15*(phi (a,b)).2/2 := by
      simp only [phi]
      have hs := le_add_of_nonneg_right (a := b) ha.le
      have hp : 0 ≤ force b a + force a b := le_trans (by positivity) h3
      gcongr

/-- Explicit control both near the ramified value and for bounded positive parameters. -/
theorem escape_bound {x : Plane} (hx : x ∈ D) :
    1 ≤ x.2 ∧ 1/x.2^2 ≤ x.1 ∧
      x.2*(1-1/x.2^3)^4 ≤ max (60*(phi x).1) (15*(phi x).2/2) := by
  rcases x with ⟨a,b⟩
  let c := (a*b)⁻¹
  have ha : 0 < a := hx.1.1
  have hab : a < b := hx.1.2
  have hb := ha.trans hab
  have hc : 0 < c := by unfold c; positivity
  have hcb : c < b := upper_axis ha hab hx.2.1 hx.2.2 rfl
  have hv : a*b*c = 1 := mul_inv_cancel₀ (mul_pos ha hb).ne'
  have hb1 := one_le_max_axis ha hab hc hcb.le hv
  refine ⟨hb1, ?_, ?_⟩
  · change 1/b^2 ≤ a
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hcb.le (mul_pos ha hb).le,hv]
  · rcases le_total a c with h|h
    · exact le_max_of_le_left (compact_first ha hab hc hcb rfl h)
    · exact le_max_of_le_right (compact_second ha hab hc hcb rfl h hb1)

end Ellipsoid
