module

public import Ellipsoids.Shapes

@[expose] public section

/-!
An iteration on squared arguments. The spread contracts geometrically, and
the common value is pinned down by the integral. No inverse elliptic functions
or estimates of their derivatives enter the argument.
-/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

/-- Interface between the integral lemmas and the iteration. -/
structure IntegralLaws : Prop where
  pos : ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z → 0 < R x y z
  mono : ∀ {x y z a b c : ℝ}, 0 < x → 0 < y → 0 < z →
    x ≤ a → y ≤ b → z ≤ c → R a b c ≤ R x y z
  scale : ∀ {x y z k : ℝ}, 0 < x → 0 < y → 0 < z → 0 < k →
    R (k^2*x) (k^2*y) (k^2*z) = R x y z / k
  dup : ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z →
    R x y z = R ((x + shift x y z) / 4) ((y + shift x y z) / 4) ((z + shift x y z) / 4)

structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Triple

def Pos (t : Triple) : Prop := 0 < t.x ∧ 0 < t.y ∧ 0 < t.z

def step (t : Triple) : Triple :=
  let l := shift t.x t.y t.z
  ⟨(t.x + l)/4, (t.y + l)/4, (t.z + l)/4⟩

def seq (t : Triple) : ℕ → Triple
  | 0 => t
  | n + 1 => (seq t n).step

def value (t : Triple) := R t.x t.y t.z

def mean (t : Triple) : ℝ := (R 1 1 1 / t.value)^2

def spread (t : Triple) : ℝ := max |t.x-t.z| |t.y-t.z|

lemma Pos.step {t : Triple} (h : t.Pos) : t.step.Pos := by
  obtain ⟨hx, hy, hz⟩ := h
  simp only [Pos, Triple.step, shift]
  exact ⟨by positivity, by positivity, by positivity⟩

lemma Pos.seq {t : Triple} (h : t.Pos) (n : ℕ) : (t.seq n).Pos := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step

lemma value_seq (L : IntegralLaws) {t : Triple} (h : t.Pos) (n : ℕ) :
    (t.seq n).value = t.value := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h.seq n
    exact (L.dup hn.1 hn.2.1 hn.2.2).symm.trans ih

lemma spread_step (t : Triple) : t.step.spread = t.spread * (1/4) := by
  simp only [spread, step]
  rw [div_sub_div_same, div_sub_div_same, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  simp only [div_eq_mul_inv, one_mul]
  rw [max_mul_of_nonneg _ _ (by positivity)]

private lemma diag (L : IntegralLaws) {s : ℝ} (hs : 0 < s) :
    R s s s = R 1 1 1 / √s := by
  simpa only [sq_sqrt hs.le, mul_one] using
    L.scale (x := 1) (y := 1) (z := 1) one_pos one_pos one_pos (sqrt_pos.2 hs)

lemma mean_near (L : IntegralLaws) {t : Triple} (h : t.Pos) :
    |t.z - t.mean| ≤ t.spread := by
  let m := min t.x (min t.y t.z)
  let M := max t.x (max t.y t.z)
  have hm : 0 < m := lt_min h.1 (lt_min h.2.1 h.2.2)
  have hM : 0 < M := h.1.trans_le (le_max_left _ _)
  have hi : t.value ≤ R 1 1 1 / √m := by
    rw [← diag L hm]
    exact L.mono hm hm hm (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  have lo : R 1 1 1 / √M ≤ t.value := by
    rw [← diag L hM]
    exact L.mono h.1 h.2.1 h.2.2 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hv : 0 < t.value := L.pos h.1 h.2.1 h.2.2
  have h1 : 0 < R 1 1 1 := L.pos one_pos one_pos one_pos
  have l : √m ≤ R 1 1 1 / t.value := by
    rw [le_div_iff₀ hv, mul_comm]
    exact (le_div_iff₀ (sqrt_pos.2 hm)).mp hi
  have u : R 1 1 1 / t.value ≤ √M := by
    rw [div_le_iff₀ hv, mul_comm]
    exact (div_le_iff₀ (sqrt_pos.2 hM)).mp lo
  have low : m ≤ t.mean := by
    simpa only [sq_sqrt hm.le, mean] using pow_le_pow_left₀ (sqrt_nonneg m) l 2
  have high : t.mean ≤ M := by
    simpa only [sq_sqrt hM.le, mean] using pow_le_pow_left₀ (div_pos h1 hv).le u 2
  have hx : |t.x-t.z| ≤ t.spread := le_max_left _ _
  have hy : |t.y-t.z| ≤ t.spread := le_max_right _ _
  have hs := (abs_nonneg _).trans hx
  obtain ⟨xl,xr⟩ := abs_le.mp hx
  obtain ⟨yl,yr⟩ := abs_le.mp hy
  have hml : t.z - t.spread ≤ m := le_min (by linarith) (le_min (by linarith) (by linarith))
  have hMu : M ≤ t.z + t.spread := max_le (by linarith) (max_le (by linarith) (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma tendsto_z (L : IntegralLaws) {t : Triple} (h : t.Pos) :
    Tendsto (fun n => (t.seq n).z) atTop (𝓝 t.mean) := by
  have sp (n : ℕ) : (t.seq n).spread = t.spread * (1/4)^n := by
    induction n with
    | zero => simp [seq]
    | succ n ih => rw [seq, spread_step, ih, pow_succ, mul_assoc]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => t.spread * (1/4)^n) (fun _ => dist_nonneg) (fun n => ?_) ?_
  · rw [Real.dist_eq]
    have e := mean_near L (h.seq n)
    rw [mean, value_seq L h, sp] at e
    exact e
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
        (by norm_num)).const_mul t.spread

end Triple
end Ellipsoid
