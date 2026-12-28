module

public import Ellipsoids.MeanAnalytic

@[expose] public section

/-! Modulus estimates for the symmetric recurrence and its initial values. -/
noncomputable section
open Set Filter Topology Real
namespace Ellipsoid.CMean

structure Major (t : Trio) (u : Triple) : Prop where
  pos : u.Pos
  s : ‖t.x+t.y‖ ≤ u.x+u.y
  p : ‖t.x*t.y‖ ≤ u.x*u.y
  z : ‖t.z‖ ≤ u.z

lemma Major.ell_bound {t : Trio} {u : Triple} (h : Major t u) :
    ‖ell t‖ ≤ shift u.x u.y u.z := by
  have he : ell t = root t.x * root t.y + root t.z * (root t.x + root t.y) := by
    unfold ell
    ring
  rw [he,shift_symmetric h.pos]
  have hxy : ‖root t.x * root t.y‖ ≤ √(u.x*u.y) := by
    apply le_sqrt_of_sq_le
    rw [← norm_pow,mul_pow,root_sq,root_sq]
    exact h.p
  refine (norm_add_le _ _).trans (add_le_add hxy (le_sqrt_of_sq_le ?_))
  rw [norm_mul,mul_pow,root_abs]
  refine mul_le_mul h.z ?_ (sq_nonneg _) h.pos.2.2.le
  have hs : (root t.x + root t.y)^2 = t.x + t.y + 2 * (root t.x * root t.y) := by
    rw [add_sq,root_sq,root_sq]
    ring
  rw [← norm_pow,hs]
  refine (norm_add_le _ _).trans (add_le_add h.s ?_)
  rw [norm_mul]
  norm_num
  rwa [norm_mul] at hxy

lemma Major.next {t : Trio} {u : Triple} (h : Major t u) : Major (step t) u.step := by
  let L := shift u.x u.y u.z
  have hl : ‖ell t‖ ≤ L := h.ell_bound
  have hp := (norm_nonneg _).trans hl
  refine ⟨h.pos.step,?_,?_,?_⟩
  · change ‖(t.x+ell t)/4+(t.y+ell t)/4‖ ≤ (u.x+L)/4+(u.y+L)/4
    rw [show (t.x+ell t)/4+(t.y+ell t)/4 = (t.x+t.y+(ell t+ell t))/4 by ring,
        norm_div]
    norm_num
    linarith only [norm_add_le (t.x+t.y) (ell t+ell t),norm_add_le (ell t) (ell t),h.s,hl]
  · change ‖(t.x+ell t)/4*((t.y+ell t)/4)‖ ≤ (u.x+L)/4*((u.y+L)/4)
    rw [show (t.x+ell t)/4*((t.y+ell t)/4) =
      (t.x*t.y + (t.x+t.y)*ell t + (ell t)^2)/16 by ring,norm_div]
    have h1 := norm_add_le (t.x*t.y + (t.x+t.y)*ell t) ((ell t)^2)
    have h2 := norm_add_le (t.x*t.y) ((t.x+t.y)*ell t)
    have h3 : ‖(t.x+t.y)*ell t‖ ≤ (u.x+u.y)*L := by
      rw [norm_mul]
      exact mul_le_mul h.s hl (norm_nonneg _) ((norm_nonneg _).trans h.s)
    have h4 : ‖ell t ^ 2‖ ≤ L^2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hl _
    norm_num
    linarith only [h1,h2,h.p,h3,h4]
  · change ‖(t.z+ell t)/4‖ ≤ (u.z+L)/4
    rw [norm_div]
    norm_num
    linarith only [norm_add_le t.z (ell t),h.z,hl]

lemma Major.nth {t : Trio} {u : Triple} (h : Major t u) (n : ℕ) :
    Major (iterate t n) (u.seq n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next

lemma Major.limit {t : Trio} {u : Triple} (h : Major t u) {M : ℝ} (hm : 0 < M) (hg : Good M t) :
    ‖mean t‖ ≤ u.mean :=
  le_of_tendsto_of_tendsto' (converges hm hg).norm (Triple.tendsto_z integralLaws h.pos)
    (fun n => (h.nth n).z)

/-- First duplication expressed through the symmetric variables. -/
def first (s p c : ℂ) : Trio :=
  let d := root (s^2-4*p)
  ⟨s*(s-d+2*c)/8, s*(s+d+2*c)/8, (p+s*c+c^2)/4⟩

lemma initial_s (s p c : ℂ) :
    (first s p c).x+(first s p c).y = (s^2+2*s*c)/4 := by simp only [first]; ring

lemma initial_p (s p c : ℂ) :
    (first s p c).x*(first s p c).y = s^2*(p+s*c+c^2)/16 := by
  simp only [first]
  linear_combination -(s^2/64) * root_sq (s^2-4*p)

private lemma real_first_aux {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    first ↑(a+b) ↑(a*b) ↑((a*b)⁻¹) =
      RealTrio (Triple.step ⟨a^2,b^2,((a*b)⁻¹)^2⟩) := by
  have hb := ha.trans hab
  have hh : root ((↑(a+b) : ℂ)^2-4*↑(a*b)) = ↑(b-a) := by
    rw [show ((↑(a+b) : ℂ)^2-4*↑(a*b)) = ↑((b-a)^2) by push_cast; ring,
      real_root (sq_nonneg _),Real.sqrt_sq (sub_nonneg.mpr hab.le)]
  have hs : shift (a^2) (b^2) (((a*b)⁻¹)^2) =
      a*b + b*(a*b)⁻¹ + (a*b)⁻¹*a := by
    simp only [shift,← mul_pow,Real.sqrt_sq (mul_pos ha hb).le,
      Real.sqrt_sq (show 0 ≤ b*(a*b)⁻¹ by positivity),
      Real.sqrt_sq (show 0 ≤ (a*b)⁻¹*a by positivity)]
  simp only [first,hh,RealTrio,Triple.step,hs,Trio.mk.injEq]
  push_cast
  constructor
  · ring
  constructor <;> ring

lemma real_first {w : Plane} (hw : w ∈ H) :
    first ↑(exp w.1) ↑(exp w.2) ↑((exp w.2)⁻¹) = RealTrio (start w).step := by
  rw [← (axes_values hw).1,← (axes_values hw).2]
  exact real_first_aux (axes_mem hw).1 (axes_mem hw).2

lemma first_major {w : Plane} (hw : w ∈ H) {s p c : ℂ}
    (hs : ‖s‖ = exp w.1) (hp : ‖p‖ = exp w.2) (hc : ‖c‖ = (exp w.2)⁻¹) :
    Major (first s p c) (start w).step := by
  let S := exp w.1
  let P := exp w.2
  let C := (exp w.2)⁻¹
  have ht : ‖p+s*c+c^2‖ ≤ P+S*C+C^2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,hc]
    refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
    rw [norm_mul,hs,hp,hc]
  have hu := (start_pos hw).step
  have hz : (start w).step.z = (P+S*C+C^2)/4 := by
    have he := congrArg Trio.z (real_first hw)
    apply Complex.ofReal_injective
    push_cast
    exact he.symm
  have hl : (start w).step.x+(start w).step.y = (S^2+2*S*C)/4 := by
    have he := initial_s (↑S) (↑P) (↑C)
    rw [real_first hw] at he
    apply Complex.ofReal_injective
    push_cast
    exact he
  have hv : (start w).step.x*(start w).step.y = S^2*(P+S*C+C^2)/16 := by
    have he := initial_p (↑S) (↑P) (↑C)
    rw [real_first hw] at he
    apply Complex.ofReal_injective
    push_cast
    exact he
  refine ⟨hu,?_,?_,?_⟩
  · rw [hl,initial_s,norm_div]
    have he := norm_add_le (s^2) (2*s*c)
    rw [norm_pow,norm_mul,norm_mul,hs,hc] at he
    norm_num at he ⊢
    exact div_le_div_of_nonneg_right he (by norm_num)
  · rw [hv,initial_p,norm_div,norm_mul,norm_pow,hs]
    norm_num
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (by norm_num)
  · rw [hz]
    change ‖(p+s*c+c^2)/4‖ ≤ _
    rw [norm_div]
    norm_num
    exact div_le_div_of_nonneg_right ht (by norm_num)

end Ellipsoid.CMean
