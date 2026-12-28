module

public import Ellipsoids.Coordinates
public import Ellipsoids.DuplicationLimit

@[expose] public section

/-! Geometric midpoint inequalities for the symmetric data in Carlson's iteration. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

def center (u v : Plane) : Plane := ((u.1 + v.1) / 2, (u.2 + v.2) / 2)

lemma center_mem {u v : Plane} (hu : u ∈ H) (hv : v ∈ H) : center u v ∈ H := by
  rw [mem_H_iff] at hu hv ⊢
  simp only [center]
  linarith

/-- A positive function satisfying the geometric midpoint bound. -/
structure GM (f : Plane → ℝ) : Prop where
  pos : ∀ u ∈ H, 0 < f u
  mid : ∀ u ∈ H, ∀ v ∈ H, (f (center u v))^2 ≤ f u * f v

namespace GM

variable {f g : Plane → ℝ}

lemma congr (hf : GM f) (he : ∀ w ∈ H, f w = g w) : GM g := by
  constructor
  · intro w hw
    rw [← he w hw]
    exact hf.pos w hw
  · intro u hu v hv
    rw [← he _ (center_mem hu hv), ← he u hu, ← he v hv]
    exact hf.mid u hu v hv

lemma const {x : ℝ} (hx : 0 < x) : GM (fun _ => x) :=
  ⟨fun _ _ => hx, fun _ _ _ _ => by simp [sq]⟩

lemma mul (hf : GM f) (hg : GM g) : GM (fun w => f w * g w) := by
  refine ⟨fun u hu => mul_pos (hf.pos u hu) (hg.pos u hu), ?_⟩
  intro u hu v hv
  have hp := mul_pos (hf.pos u hu) (hf.pos v hv)
  simp only [mul_pow]
  exact (mul_le_mul (hf.mid u hu v hv) (hg.mid u hu v hv) (sq_nonneg _) hp.le).trans_eq
    (by ring)

lemma sqr (hf : GM f) : GM (fun w => (f w)^2) := by
  simpa only [sq] using hf.mul hf

private lemma cross {a b c d e j : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hj : 0 < j) (h : e^2 ≤ a*b) (k : j^2 ≤ c*d) :
    (e+j)^2 ≤ (a+c)*(b+d) := by
  have hprod := mul_le_mul h k (sq_nonneg _) (mul_pos ha hb).le
  have hsq : (2*e*j)^2 ≤ (a*d+c*b)^2 := by
    nlinarith only [hprod, sq_nonneg (a*d-c*b)]
  have hcross := (sq_le_sq₀ (by positivity : 0 ≤ 2*e*j) (by positivity : 0 ≤ a*d+c*b)).mp hsq
  nlinarith only [h,k,hcross]

lemma add (hf : GM f) (hg : GM g) : GM (fun w => f w + g w) := by
  refine ⟨fun u hu => add_pos (hf.pos u hu) (hg.pos u hu), ?_⟩
  intro u hu v hv
  have hm := center_mem hu hv
  exact cross (hf.pos u hu) (hf.pos v hv) (hg.pos u hu) (hg.pos v hv)
    (hf.pos _ hm) (hg.pos _ hm) (hf.mid u hu v hv) (hg.mid u hu v hv)

lemma root (hf : GM f) : GM (fun w => √(f w)) := by
  refine ⟨fun u hu => sqrt_pos.2 (hf.pos u hu), ?_⟩
  intro u hu v hv
  simp only [sq_sqrt (hf.pos _ (center_mem hu hv)).le, ← sqrt_mul (hf.pos u hu).le]
  exact (le_sqrt (hf.pos _ (center_mem hu hv)).le
    (mul_pos (hf.pos u hu) (hf.pos v hv)).le).mpr (hf.mid u hu v hv)

lemma exponential {l : Plane → ℝ}
    (hl : ∀ u v, l (center u v) + l (center u v) = l u + l v) :
    GM (fun u => exp (l u)) := by
  refine ⟨fun _ _ => exp_pos _, ?_⟩
  intro u _ v _
  simp only [sq, ← exp_add, hl u v, le_refl]

lemma sumAxis : GM (fun w => exp w.1) :=
  exponential (l := fun w => w.1) (by intros; simp only [center]; ring)

lemma productAxis : GM (fun w => exp w.2) :=
  exponential (l := fun w => w.2) (by intros; simp only [center]; ring)

lemma polarAxis : GM (fun w => (exp w.2)⁻¹) := by
  simpa only [exp_neg] using
    (exponential (l := fun w => -w.2) (by intros; simp only [center]; ring))

end GM

def start (w : Plane) : Triple :=
  ⟨(axes w).1 ^ 2, (axes w).2 ^ 2, (((axes w).1 * (axes w).2)⁻¹) ^ 2⟩

lemma start_pos {w : Plane} (hw : w ∈ H) : (start w).Pos := by
  obtain ⟨ha,hab⟩ := axes_mem hw
  have hb := ha.trans hab
  simp only [start, Triple.Pos]
  exact ⟨by positivity, by positivity, by positivity⟩

structure SymmetricGM (D : Plane → Triple) : Prop where
  pos : ∀ w ∈ H, (D w).Pos
  sum : GM (fun w => (D w).x + (D w).y)
  prod : GM (fun w => (D w).x * (D w).y)
  last : GM (fun w => (D w).z)

private lemma shift_square {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    shift (a^2) (b^2) (c^2) = a*b + b*c + c*a := by
  simp only [shift, ← mul_pow, sqrt_sq (mul_pos ha hb).le, sqrt_sq (mul_pos hb hc).le,
    sqrt_sq (mul_pos hc ha).le]

private lemma first_shift {w : Plane} (hw : w ∈ H) :
    shift (start w).x (start w).y (start w).z =
      (axes w).1 * (axes w).2 + (axes w).2 * ((axes w).1 * (axes w).2)⁻¹ +
      ((axes w).1 * (axes w).2)⁻¹ * (axes w).1 := by
  obtain ⟨ha,hab⟩ := axes_mem hw
  have hb := ha.trans hab
  exact shift_square ha hb (by positivity)

lemma initial_GM : SymmetricGM (fun w => (start w).step) := by
  have z := GM.sumAxis
  have p := GM.productAxis
  have c := GM.polarAxis
  have r := (p.add (z.mul c)).add c.sqr
  have q := GM.const (by norm_num : (0:ℝ) < 1/4)
  refine ⟨fun _ hw => (start_pos hw).step, ?_, ?_, ?_⟩
  · apply (((z.sqr.add ((GM.const (by norm_num : (0:ℝ) < 2)).mul (z.mul c)))).mul q).congr
    intro w hw
    simp only [Triple.step, first_shift hw]
    simp only [start, ← (axes_values hw).1, ← (axes_values hw).2]
    ring
  · apply ((z.sqr.mul r).mul q.sqr).congr
    intro w hw
    simp only [Triple.step, first_shift hw]
    simp only [start, ← (axes_values hw).1, ← (axes_values hw).2]
    ring
  · apply (r.mul q).congr
    intro w hw
    simp only [Triple.step, first_shift hw]
    simp only [start, ← (axes_values hw).1, ← (axes_values hw).2]
    ring

lemma shift_symmetric {t : Triple} (h : t.Pos) :
    shift t.x t.y t.z = √(t.x*t.y) + √(t.z * ((t.x+t.y) + 2 * √(t.x*t.y))) := by
  obtain ⟨hx,hy,hz⟩ := h
  have hxy : (t.x+t.y) + 2 * √(t.x*t.y) = (√t.x + √t.y)^2 := by
    rw [sqrt_mul hx.le]
    nlinarith only [sq_sqrt hx.le, sq_sqrt hy.le]
  rw [hxy, sqrt_mul hz.le, sqrt_sq (by positivity)]
  simp only [shift, sqrt_mul hy.le, sqrt_mul hz.le]
  ring

lemma SymmetricGM.step {D : Plane → Triple} (h : SymmetricGM D) :
    SymmetricGM (fun w => (D w).step) := by
  have two := GM.const (by norm_num : (0:ℝ) < 2)
  have q := GM.const (by norm_num : (0:ℝ) < 1/4)
  have l : GM (fun w => shift (D w).x (D w).y (D w).z) :=
    (h.prod.root.add (h.last.mul (h.sum.add (two.mul h.prod.root))).root).congr
      (fun w hw => (shift_symmetric (h.pos w hw)).symm)
  refine ⟨fun w hw => (h.pos w hw).step, ?_, ?_, ?_⟩
  · apply ((h.sum.add (two.mul l)).mul q).congr
    intro w _
    simp only [Triple.step]
    ring
  · apply (((h.prod.add (h.sum.mul l)).add l.sqr).mul q.sqr).congr
    intro w _
    simp only [Triple.step]
    ring
  · apply ((h.last.add l).mul q).congr
    intro w _
    simp only [Triple.step]
    ring

lemma iterates_GM (n : ℕ) : SymmetricGM (fun w => (start w).seq (n+1)) := by
  induction n with
  | zero => exact initial_GM
  | succ n ih => exact ih.step

end Ellipsoid
