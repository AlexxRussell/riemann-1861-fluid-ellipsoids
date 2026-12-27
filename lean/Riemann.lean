import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.LinearCombination

/-! ## Shapes -/

/-! Riemann's volume-normalized two-axis problem. -/

noncomputable section
open Real MeasureTheory Set
namespace Ellipsoid

abbrev Plane := ℝ × ℝ

def U : Set Plane := {x | 0 < x.1 ∧ x.1 < x.2}

def kernel (x y z t : ℝ) : ℝ :=
  1 / Real.sqrt ((t + x) * (t + y) * (t + z))

def R (x y z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), kernel x y z t

def grav (x : Plane) : ℝ := R (x.1 ^ 2) (x.2 ^ 2) (((x.1 * x.2)⁻¹) ^ 2)

def kin (A B : ℝ) (x : Plane) : ℝ :=
  A / (x.2 - x.1) ^ 2 + B / (x.2 + x.1) ^ 2

def energy (A B : ℝ) (x : Plane) : ℝ := kin A B x - 2 * grav x

def chart (x : Plane) : Plane := (log (x.1 + x.2), log (x.1 * x.2))

def H : Set Plane := {w | 4 * exp w.2 < (exp w.1) ^ 2}

def axes (w : Plane) : Plane :=
  ((exp w.1 - √((exp w.1) ^ 2 - 4 * exp w.2)) / 2,
   (exp w.1 + √((exp w.1) ^ 2 - 4 * exp w.2)) / 2)

def rot (A B : ℝ) (w : Plane) : ℝ :=
  A / ((exp w.1) ^ 2 - 4 * exp w.2) + B / (exp w.1) ^ 2

def shift (x y z : ℝ) : ℝ := √(x * y) + √(y * z) + √(z * x)

def stationary (A B : ℝ) (x : Plane) : Prop :=
  HasFDerivAt (energy A B) (0 : Plane →L[ℝ] ℝ) x

def positiveHessian (f : Plane → ℝ) (x : Plane) : Prop :=
  ∀ d : Plane, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x d d

end Ellipsoid

end

/-! ## Coordinates -/

/-! The open chamber in sum and product coordinates. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

lemma open_U : IsOpen U :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)

lemma open_H : IsOpen H :=
  isOpen_lt (continuous_const.mul continuous_snd.rexp) (continuous_fst.rexp.pow 2)

lemma mem_H_iff {w : Plane} : w ∈ H ↔ log 4 + w.2 < 2 * w.1 := by
  change 4 * exp w.2 < (exp w.1) ^ 2 ↔ _
  rw [← exp_lt_exp (x := log 4 + w.2), exp_add, exp_log (by norm_num : (0:ℝ) < 4),
    two_mul, exp_add, sq]

lemma convex_H : Convex ℝ H := by
  intro u hu v hv a b ha hb hab
  rw [mem_H_iff] at hu hv ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · subst a
    have hb1 : b = 1 := by linarith
    simpa [hb1] using hv
  · nlinarith only [mul_lt_mul_of_pos_left hu h, mul_le_mul_of_nonneg_left hv.le hb,
      congrArg (fun t : ℝ => t * log 4) hab]

lemma chart_exp {x : Plane} (hx : x ∈ U) :
    exp (chart x).1 = x.1 + x.2 ∧ exp (chart x).2 = x.1 * x.2 := by
  obtain ⟨ha, hab⟩ := hx
  have hb := ha.trans hab
  exact ⟨exp_log (by positivity), exp_log (by positivity)⟩

lemma chart_mem {x : Plane} (hx : x ∈ U) : chart x ∈ H := by
  change 4 * exp (chart x).2 < (exp (chart x).1) ^ 2
  rw [(chart_exp hx).1, (chart_exp hx).2]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hx.2)]

lemma axes_mem {w : Plane} (hw : w ∈ H) : axes w ∈ U := by
  have hd : 0 < (exp w.1) ^ 2 - 4 * exp w.2 := sub_pos.mpr hw
  have hs := sqrt_pos.2 hd
  have hl : √(exp w.1 ^ 2 - 4 * exp w.2) < exp w.1 := by
    rw [sqrt_lt' (exp_pos _)]
    linarith [exp_pos w.2]
  change 0 < (exp w.1 - _) / 2 ∧ (exp w.1 - _) / 2 < (exp w.1 + _) / 2
  constructor <;> linarith

lemma axes_values {w : Plane} (hw : w ∈ H) :
    (axes w).1 + (axes w).2 = exp w.1 ∧ (axes w).1 * (axes w).2 = exp w.2 := by
  have hd : 0 < (exp w.1) ^ 2 - 4 * exp w.2 := sub_pos.mpr hw
  simp only [axes]
  constructor
  · ring
  · nlinarith only [sq_sqrt hd.le]

lemma chart_axes {w : Plane} (hw : w ∈ H) : chart (axes w) = w := by
  simp only [chart, (axes_values hw).1, (axes_values hw).2, log_exp, Prod.mk.eta]

lemma axes_chart {x : Plane} (hx : x ∈ U) : axes (chart x) = x := by
  have h : (x.1 + x.2)^2 - 4 * (x.1*x.2) = (x.2-x.1)^2 := by ring
  simp only [axes, (chart_exp hx).1, (chart_exp hx).2, h, sqrt_sq (sub_nonneg.mpr hx.2.le)]
  ext <;> dsimp <;> ring

lemma rot_chart (A B : ℝ) {x : Plane} (hx : x ∈ U) : rot A B (chart x) = kin A B x := by
  have h : (x.1 + x.2)^2 - 4 * (x.1*x.2) = (x.2-x.1)^2 := by ring
  rw [rot, (chart_exp hx).1, (chart_exp hx).2, h, kin, add_comm x.1 x.2]

lemma kin_axes (A B : ℝ) {w : Plane} (hw : w ∈ H) : kin A B (axes w) = rot A B w := by
  rw [← rot_chart A B (axes_mem hw), chart_axes hw]

lemma chart_smooth {x : Plane} (hx : x ∈ U) : ContDiffAt ℝ 2 chart x := by
  obtain ⟨ha, hab⟩ := hx
  have hb := ha.trans hab
  unfold chart
  fun_prop (disch := positivity)

lemma axes_smooth {w : Plane} (hw : w ∈ H) : ContDiffAt ℝ 2 axes w := by
  have hd : 0 < (exp w.1) ^ 2 - 4 * exp w.2 := sub_pos.mpr hw
  unfold axes
  fun_prop (disch := first | exact hd.ne' | norm_num)

lemma kin_smooth (A B : ℝ) {x : Plane} (hx : x ∈ U) : ContDiffAt ℝ 2 (kin A B) x := by
  obtain ⟨ha, hab⟩ := hx
  have hb := ha.trans hab
  have hd := sub_pos.mpr hab
  unfold kin
  fun_prop (disch := positivity)

lemma rot_smooth (A B : ℝ) {w : Plane} (hw : w ∈ H) : ContDiffAt ℝ 2 (rot A B) w := by
  have hd : 0 < (exp w.1) ^ 2 - 4 * exp w.2 := sub_pos.mpr hw
  unfold rot
  fun_prop (disch := first | exact hd.ne' | positivity)

lemma rot_pos {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) {w : Plane} (hw : w ∈ H) :
    0 < rot A B w := by
  have hd : 0 < (exp w.1) ^ 2 - 4 * exp w.2 := sub_pos.mpr hw
  unfold rot
  positivity

end Ellipsoid

end

/-! ## DuplicationLimit -/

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

end

/-! ## Geometric -/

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

end

/-! ## Potential -/

/-! The limit of the last squared argument is inversely proportional
to the square of the gravitational integral. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

lemma grav_pos (L : IntegralLaws) {x : Plane} (hx : x ∈ U) : 0 < grav x := by
  obtain ⟨ha,hab⟩ := hx
  have hb := ha.trans hab
  unfold grav
  exact L.pos (by positivity) (by positivity) (by positivity)

lemma mean_pos (L : IntegralLaws) {w : Plane} (hw : w ∈ H) :
    0 < (start w).mean := by
  have h1 : 0 < R 1 1 1 := L.pos one_pos one_pos one_pos
  have h2 : 0 < (start w).value := grav_pos L (axes_mem hw)
  unfold Triple.mean
  positivity

lemma limit_GM (L : IntegralLaws) : GM (fun w => (start w).mean) := by
  refine ⟨fun _ hw => mean_pos L hw, ?_⟩
  intro u hu v hv
  have lim (w : Plane) (hw : w ∈ H) :
      Tendsto (fun n : ℕ => ((start w).seq (n+1)).z) atTop (𝓝 (start w).mean) :=
    (Triple.tendsto_z L (start_pos hw)).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto' ((lim _ (center_mem hu hv)).pow 2)
    ((lim u hu).mul (lim v hv)) (fun n => (iterates_GM n).last.mid u hu v hv)

lemma log_mean (L : IntegralLaws) {w : Plane} (hw : w ∈ H) :
    log (start w).mean = 2 * (log (R 1 1 1) - log (grav (axes w))) := by
  have h1 : 0 < R 1 1 1 := L.pos one_pos one_pos one_pos
  change log ((R 1 1 1 / grav (axes w)) ^ 2) = _
  rw [log_pow, log_div h1.ne' (grav_pos L (axes_mem hw)).ne']
  norm_num

theorem gravity_midpoint (L : IntegralLaws) {u v : Plane} (hu : u ∈ H) (hv : v ∈ H) :
    log (grav (axes u)) + log (grav (axes v)) ≤
      2 * log (grav (axes (center u v))) := by
  have h := log_le_log (pow_pos (mean_pos L (center_mem hu hv)) 2)
    ((limit_GM L).mid u hu v hv)
  rw [log_pow, log_mul (mean_pos L hu).ne' (mean_pos L hv).ne', log_mean L (center_mem hu hv),
    log_mean L hu, log_mean L hv] at h
  norm_num at h
  linarith

lemma grav_scale_lower (L : IntegralLaws) (x : Plane) (hx : x ∈ U) (k : ℝ) (hk : 1 ≤ k) :
    grav x / k ≤ grav (k • x) := by
  obtain ⟨ha,hab⟩ := hx
  have hb := ha.trans hab
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  let c := (x.1 * x.2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have he : 0 < k * x.1 * (k * x.2) := by positivity
  have h1 : (k * x.1 * (k * x.2))⁻¹ ≤ c := by
    unfold c
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (mul_pos ha hb)
    exact mul_le_mul (le_mul_of_one_le_left ha.le hk)
        (le_mul_of_one_le_left hb.le hk) hb.le (mul_pos hk0 ha).le
  have h2 : ((k * x.1 * (k * x.2))⁻¹)^2 ≤ k^2*c^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (inv_pos.mpr he).le (h1.trans (le_mul_of_one_le_left hc.le hk)) 2
  change R (x.1^2) (x.2^2) (c^2) / k ≤
    R ((k*x.1)^2) ((k*x.2)^2) (((k*x.1*(k*x.2))⁻¹)^2)
  rw [← L.scale (by positivity) (by positivity) (by positivity) hk0, mul_pow k x.1, mul_pow k x.2]
  exact L.mono (by positivity) (by positivity) (by positivity) le_rfl le_rfl h2

lemma grav_box (L : IntegralLaws) (m : ℝ) (hm : 0 < m) :
    ∃ C : ℝ, ∀ x ∈ U, m ≤ x.1 → x.2 ≤ 1/m → grav x ≤ C := by
  refine ⟨R (m^2) (m^2) ((m^2)^2), ?_⟩
  intro x hx h1 h2
  have ha := hx.1
  have hb := ha.trans hx.2
  have hc : m^2 ≤ (x.1 * x.2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul (hx.2.le.trans h2) h2 hb.le (by positivity)
    calc
      m^2 * (x.1*x.2) ≤ m^2 * (1/m * (1/m)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 1 := by field_simp
  exact L.mono (by positivity) (by positivity) (by positivity)
    (pow_le_pow_left₀ hm.le h1 _) (pow_le_pow_left₀ hm.le (h1.trans hx.2.le) _)
    (pow_le_pow_left₀ (sq_nonneg _) hc _)

end Ellipsoid

end

/-! ## LineCalculus -/

/-! Scalar second derivatives along straight lines and at contact of two levels. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

lemma line_smooth {f : Plane → ℝ} {x d : Plane} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (x + t • d)) :
    ContDiffAt ℝ 2 (fun s : ℝ => f (x + s • d)) t :=
  hf.comp t (f := fun s : ℝ => x + s • d) (by fun_prop)

set_option maxHeartbeats 600000 in
lemma line_second {f : Plane → ℝ} {x d : Plane} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (x + t • d)) :
    deriv (deriv (fun s : ℝ => f (x + s • d))) t =
      fderiv ℝ (fderiv ℝ f) (x + t • d) d d := by
  have he : deriv (fun s : ℝ => f (x + s • d)) =ᶠ[𝓝 t]
      (fun s : ℝ => fderiv ℝ f (x + s • d) d) := by
    have hcont : ContinuousAt (fun s : ℝ => x + s • d) t := by fun_prop
    filter_upwards [hcont.eventually (hf.eventually (by simp))] with s hs
    exact (hs.differentiableAt (by norm_num)).deriv_comp_add_smul
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (x + t • d) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa only [zero_add, one_smul] using (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).smul_const d)
  have h2 := (hfd.hasFDerivAt.comp_hasDerivAt t hl).clm_apply (hasDerivAt_const t d)
  rw [he.deriv_eq]
  simpa only [Function.comp_apply, map_zero, add_zero] using h2.deriv

lemma line_second_zero {f : Plane → ℝ} {x : Plane} (d : Plane)
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun s : ℝ => f (x + s • d))) 0 = fderiv ℝ (fderiv ℝ f) x d d := by
  have h0 : ContDiffAt ℝ 2 f (x + (0:ℝ) • d) := by simpa
  simpa only [zero_smul, add_zero] using line_second h0

lemma diff_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt_one

lemma second_sub {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun t => f t - g t)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have he : deriv (fun t => f t - g t) =ᶠ[𝓝 x] (fun t => deriv f t - deriv g t) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with t ht hu
    exact deriv_fun_sub (ht.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))
  rw [he.deriv_eq, deriv_fun_sub (diff_deriv hf) (diff_deriv hg)]

lemma second_log {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (hp : 0 < f x) :
    deriv (deriv (fun t => log (f t))) x =
    (deriv (deriv f) x * f x - deriv f x * deriv f x) / f x ^ 2 := by
  have he : deriv (fun t => log (f t)) =ᶠ[𝓝 x] (fun t => deriv f t / f t) := by
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually_ne hp.ne'] with t ht hu
    exact ((ht.differentiableAt (by norm_num)).hasDerivAt.log hu).deriv
  rw [he.deriv_eq]
  exact ((diff_deriv hf).hasDerivAt.fun_div
    (hf.differentiableAt (by norm_num)).hasDerivAt hp.ne').deriv

/-- Curvature transfers from the logarithmic ratio at a stationary contact. -/
lemma log_contact {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hp : 0 < f 0) (he : f 0 = g 0) (hs : deriv (fun t => f t - g t) 0 = 0)
    (hc : 0 < deriv (deriv (fun t => log (f t) - log (g t))) 0) :
    deriv (fun t => log (f t) - log (g t)) 0 = 0 ∧
      0 < deriv (deriv (fun t => f t - g t)) 0 := by
  have hq := hp.trans_eq he
  have hf' := hf.differentiableAt (by norm_num)
  have hg' := hg.differentiableAt (by norm_num)
  rw [deriv_fun_sub hf' hg', sub_eq_zero] at hs
  constructor
  · rw [deriv_fun_sub (hf'.log hp.ne') (hg'.log hq.ne'),
      (hf'.hasDerivAt.log hp.ne').deriv, (hg'.hasDerivAt.log hq.ne').deriv, he, hs, sub_self]
  · rw [second_sub (hf.log hp.ne') (hg.log hq.ne'), second_log hf hp, second_log hg hq,
      hs, he, ← sub_div] at hc
    have hn := (div_pos_iff_of_pos_right (pow_pos hq 2)).mp hc
    rw [second_sub hf hg]
    apply pos_of_mul_pos_left _ hq.le
    nlinarith only [hn]

/-- A midpoint bound on a neighborhood controls the second derivative. -/
lemma second_nonpos_of_mid {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f (-t) + f t ≤ 2 * f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! h
  have hc : ContinuousAt (deriv (deriv f)) 0 :=
    ((hf.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  have hev := ((hf.eventually (by simp)).and (hc.eventually (lt_mem_nhds h))).and hm
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp hev
  have near (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      (ContDiffAt ℝ 2 f t ∧ 0 < deriv (deriv f) t) ∧ f (-t) + f t ≤ 2*f 0 := by
    apply hnear
    rwa [Real.dist_eq, sub_zero, abs_lt]
  have hsc : StrictConvexOn ℝ (Ioo (-ε) ε) f := by
    apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    · exact fun t ht => (near t ht).1.1.continuousAt.continuousWithinAt
    · exact fun t ht => (near t ht).1.2
  have hl : -(ε/2) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hr : ε/2 ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hmid := hsc.2 hl hr (by linarith) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul, show (1/2:ℝ)*(-(ε/2)) + 1/2*(ε/2) = 0 by ring] at hmid
  linarith only [hmid, (near _ hr).2]

lemma rise_on_unit {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f t)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, 0 < deriv (deriv f) t)
    (h0 : deriv f 0 = 0) : f 0 < f 1 := by
  have hsc : StrictConvexOn ℝ (Icc (0:ℝ) 1) f :=
    strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) h2
  have hl : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hr : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hs := hsc.deriv_lt_slope hl hr zero_lt_one ((hf 0 hl).differentiableAt (by norm_num))
  simpa only [slope_def_field, sub_zero, div_one, h0, sub_pos] using hs

end Ellipsoid

end

/-! ## LevelComparison -/

/-!
Comparison at a negative energy level. The conclusion includes the actual
second derivative at the contact, not only the strict minimum property.
-/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

structure Level (f g : Plane → ℝ) : Prop where
  sf : ∀ w ∈ H, ContDiffAt ℝ 2 f w
  sg : ∀ w ∈ H, ContDiffAt ℝ 2 g w
  pf : ∀ w ∈ H, 0 < f w
  pg : ∀ w ∈ H, 0 < g w
  bend : ∀ w ∈ H, positiveHessian (fun z => log (f z)) w
  mid : ∀ w ∈ H, ∀ d : Plane, ∀ t : ℝ, w + (-t) • d ∈ H → w + t • d ∈ H →
    log (g (w + (-t) • d)) + log (g (w + t • d)) ≤ 2 * log (g w)

def test (f g : Plane → ℝ) (w : Plane) := log (f w) - log (g w)

namespace Level
variable {f g : Plane → ℝ} (L : Level f g)
include L

lemma smooth {w : Plane} (hw : w ∈ H) : ContDiffAt ℝ 2 (test f g) w :=
  ((L.sf w hw).log (L.pf w hw).ne').sub ((L.sg w hw).log (L.pg w hw).ne')

lemma weak {w : Plane} (hw : w ∈ H) (d : Plane) :
    fderiv ℝ (fderiv ℝ (fun z => log (g z))) w d d ≤ 0 := by
  have hs := (L.sg w hw).log (L.pg w hw).ne'
  rw [← line_second_zero d hs]
  apply second_nonpos_of_mid
  · apply line_smooth (f := fun z => log (g z)) (x := w) (d := d)
    simpa only [zero_smul, add_zero]
  · have ha : ContinuousAt (fun t : ℝ => w + (-t) • d) 0 := by fun_prop
    have hb : ContinuousAt (fun t : ℝ => w + t • d) 0 := by fun_prop
    have hl : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w + (-t) • d ∈ H :=
      ha.eventually (open_H.eventually_mem (by simpa))
    have hr : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w + t • d ∈ H :=
      hb.eventually (open_H.eventually_mem (by simpa))
    filter_upwards [hl,hr] with t ht hu
    simpa only [zero_smul, add_zero] using L.mid w hw d t ht hu

lemma strict {x d : Plane} {t : ℝ} (ht : x + t • d ∈ H) (hd : d ≠ 0) :
    0 < deriv (deriv (fun s : ℝ => test f g (x + s • d))) t := by
  have hf := (L.sf _ ht).log (L.pf _ ht).ne'
  have hg := (L.sg _ ht).log (L.pg _ ht).ne'
  unfold test
  rw [second_sub (line_smooth hf) (line_smooth hg), line_second hf, line_second hg]
  exact sub_pos.mpr (lt_of_le_of_lt (L.weak ht d) (L.bend _ ht d hd))

lemma contact {x : Plane} (hx : x ∈ H) (he : f x = g x)
    (hs : HasFDerivAt (fun y => f y - g y) (0 : Plane →L[ℝ] ℝ) x)
    {d : Plane} (hd : d ≠ 0) :
    deriv (fun t : ℝ => test f g (x + t • d)) 0 = 0 ∧
      0 < fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x d d := by
  have ht : x + (0:ℝ) • d ∈ H := by simpa
  have hdiff : deriv (fun t : ℝ => f (x+t • d) - g (x+t • d)) 0 = 0 := by
    have h0 : DifferentiableAt ℝ (fun y => f y - g y) (x + (0:ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hs.differentiableAt
    simpa only [zero_smul, add_zero, hs.fderiv, zero_apply] using
      (h0.deriv_comp_add_smul (x := x) (y := d) (t := (0:ℝ)))
  rw [← line_second_zero d ((L.sf x hx).sub (L.sg x hx))]
  exact log_contact (line_smooth (L.sf _ ht)) (line_smooth (L.sg _ ht))
    (L.pf _ ht) (by simpa) hdiff (L.strict ht hd)

theorem compare {x : Plane} (hx : x ∈ H) (he : f x = g x)
    (hs : HasFDerivAt (fun y => f y - g y) (0 : Plane →L[ℝ] ℝ) x) :
    positiveHessian (fun y => f y - g y) x ∧ ∀ y ∈ H, y ≠ x → g y < f y := by
  refine ⟨fun _ hd => (L.contact hx he hs hd).2, ?_⟩
  intro y hy hne
  have hd : y-x ≠ 0 := sub_ne_zero.mpr hne
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • (y-x) ∈ H := by
    have h := convex_H hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [show x + t • (y-x) = (1-t) • x + t • y by module]
    exact h
  have hr := rise_on_unit (f := fun t : ℝ => test f g (x + t • (y-x)))
    (fun t ht => line_smooth (L.smooth (mem t ht)))
    (fun t ht => L.strict (mem t ht) hd)
    (L.contact hx he hs hd).1
  have hp : log (g y) < log (f y) := by
    simpa only [zero_smul, one_smul, add_zero, add_sub_cancel, add_sub_cancel_left, test, he, sub_self,
      sub_pos] using hr
  exact (log_lt_log_iff (L.pg y hy) (L.pf y hy)).mp hp

end Level
end Ellipsoid

end

/-! ## Transport -/

/-! At a critical point the second derivative pulls back by congruence. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

set_option maxHeartbeats 800000 in
theorem second_comp_critical {f : Plane → ℝ} {g : Plane → Plane} {w : Plane}
    (hf : ContDiffAt ℝ 2 f (g w)) (hg : ContDiffAt ℝ 2 g w)
    (hs : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) (g w)) (d : Plane) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) w d d =
    fderiv ℝ (fderiv ℝ f) (g w) (fderiv ℝ g w d) (fderiv ℝ g w d) := by
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 w]
      (fun v => ((fderiv ℝ f ∘ g) v).comp (fderiv ℝ g v)) := by
    filter_upwards [hg.eventually (by simp),
      hg.continuousAt.eventually (hf.eventually (by simp))] with v hv hu
    exact fderiv_comp v (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hchain := (hdf.hasFDerivAt.comp w (hg.differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    hdg.hasFDerivAt
  rw [he.fderiv_eq, hchain.fderiv]
  simp [hs.fderiv]

theorem left_inverse_tangent {x : Plane} (hx : x ∈ U) (d : Plane) :
    fderiv ℝ axes (chart x) (fderiv ℝ chart x d) = d := by
  have he : (axes ∘ chart) =ᶠ[𝓝 x] id := by
    filter_upwards [open_U.mem_nhds hx] with v hv
    exact axes_chart hv
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((axes_smooth (chart_mem hx)).differentiableAt (by norm_num))
    ((chart_smooth hx).differentiableAt (by norm_num)), fderiv_id] at h
  exact DFunLike.congr_fun h d

theorem hessian_from_chart {f : Plane → ℝ} {x : Plane} (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f x) (hs : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x)
    (hp : positiveHessian (f ∘ axes) (chart x)) : positiveHessian f x := by
  intro d hd
  have hd' : fderiv ℝ chart x d ≠ 0 := by
    intro he
    exact hd (by simpa [he] using (left_inverse_tangent hx d).symm)
  have hf' : ContDiffAt ℝ 2 f (axes (chart x)) := by rwa [axes_chart hx]
  have hs' : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) (axes (chart x)) := by rwa [axes_chart hx]
  have h := hp _ hd'
  rw [second_comp_critical hf' (axes_smooth (chart_mem hx)) hs',
    left_inverse_tangent hx, axes_chart hx] at h
  exact h

end Ellipsoid

end

/-! ## Energy -/

/-! The real comparison principle for the constrained Riemann energy. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

/-- The two remaining differential inputs. Both are proved in the final assembly. -/
structure AnalysisLaws : Prop extends IntegralLaws where
  smooth : ∀ {x : Plane}, x ∈ U → ContDiffAt ℝ 2 grav x
  curvature : ∀ {A B h : ℝ}, 0 < A → 0 ≤ B → 0 < h →
    ∀ {w : Plane}, w ∈ H → positiveHessian (fun v => log (rot A B v + h)) w

lemma smooth_energy (L : AnalysisLaws) (A B : ℝ) {x : Plane} (hx : x ∈ U) :
    ContDiffAt ℝ 2 (energy A B) x :=
  (kin_smooth A B hx).sub (contDiffAt_const.mul (L.smooth hx))

def upper (A B h : ℝ) (w : Plane) := rot A B w + h
def lower (w : Plane) := 2 * grav (axes w)

lemma shape_level (L : AnalysisLaws) {A B h : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hh : 0 < h) :
    Level (upper A B h) lower := by
  have pos (w : Plane) (hw : w ∈ H) := grav_pos L.toIntegralLaws (axes_mem hw)
  refine ⟨fun w hw => (rot_smooth A B hw).add contDiffAt_const,
    fun w hw => contDiffAt_const.mul ((L.smooth (axes_mem hw)).comp w (axes_smooth hw)),
    fun _ hw => add_pos (rot_pos hA hB hw) hh,
    fun w hw => mul_pos (by norm_num) (pos w hw),
    fun _ hw => L.curvature hA hB hh hw, ?_⟩
  intro w hw d t hm hp
  have hc : center (w + (-t) • d) (w + t • d) = w := by
    ext <;> simp [center] <;> ring
  have hmid := gravity_midpoint L.toIntegralLaws hm hp
  rw [hc] at hmid
  unfold lower
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (pos _ hm).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) (pos _ hp).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) (pos _ hw).ne']
  linarith

lemma shifted_eq {w : Plane} (hw : w ∈ H) (A B h : ℝ) :
    upper A B h w - lower w = (energy A B ∘ axes) w + h := by
  simp only [upper, lower, Function.comp_apply, energy, kin_axes A B hw]
  ring

lemma critical_in_chart {A B : ℝ} {x : Plane} (hx : x ∈ U) (hs : stationary A B x)
    (h : ℝ) : HasFDerivAt (fun w => upper A B h w - lower w)
      (0 : Plane →L[ℝ] ℝ) (chart x) := by
  have hs' : HasFDerivAt (energy A B) (0 : Plane →L[ℝ] ℝ) (axes (chart x)) := by
    rw [axes_chart hx]
    exact hs
  have hcomp : HasFDerivAt (energy A B ∘ axes) (0 : Plane →L[ℝ] ℝ) (chart x) := by
    simpa using hs'.comp (chart x)
      ((axes_smooth (chart_mem hx)).differentiableAt (by norm_num)).hasFDerivAt
  apply (hcomp.add_const h).congr_of_eventuallyEq
  filter_upwards [open_H.mem_nhds (chart_mem hx)] with w hw
  exact shifted_eq hw A B h

lemma shift_curvature {A B h : ℝ} {w : Plane} (hw : w ∈ H)
    (hc : positiveHessian (fun v => upper A B h v - lower v) w) :
    positiveHessian (energy A B ∘ axes) w := by
  have he : (fun v => upper A B h v - lower v) =ᶠ[𝓝 w]
      (fun v => (energy A B ∘ axes) v + h) := by
    filter_upwards [open_H.mem_nhds hw] with v hv
    exact shifted_eq hv A B h
  have hd : fderiv ℝ (fun v => upper A B h v - lower v) =ᶠ[𝓝 w]
      fderiv ℝ (energy A B ∘ axes) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with v hv
    rw [hv, fderiv_add_const]
  intro d hn
  rw [← hd.fderiv_eq]
  exact hc d hn

/-- Every negative stationary point is strictly better than every other shape. -/
theorem strict_minimum (L : AnalysisLaws) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {x : Plane} (hx : x ∈ U) (hs : stationary A B x) (hn : energy A B x < 0) :
    positiveHessian (energy A B) x ∧
    ∀ y ∈ U, y ≠ x → energy A B x < energy A B y := by
  let h := -energy A B x
  have hh : 0 < h := neg_pos.mpr hn
  have hw := chart_mem hx
  have he : upper A B h (chart x) = lower (chart x) := by
    rw [← sub_eq_zero, shifted_eq hw, Function.comp_apply, axes_chart hx]
    exact add_neg_cancel _
  obtain ⟨hc,hm⟩ := (shape_level L hA hB hh).compare hw he (critical_in_chart hx hs h)
  refine ⟨hessian_from_chart hx (smooth_energy L A B hx) hs (shift_curvature hw hc), ?_⟩
  intro y hy hne
  have hy' : chart y ≠ chart x := by
    intro ho
    exact hne (by rw [← axes_chart hy, ho, axes_chart hx])
  have hp := sub_pos.mpr (hm _ (chart_mem hy) hy')
  rw [shifted_eq (chart_mem hy), Function.comp_apply, axes_chart hy] at hp
  exact sub_pos.mp hp

end Ellipsoid

end

/-! ## IntegralBounds -/

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Ellipsoid

private theorem one_div_sqrt_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    1 / √v ≤ 1 / √u :=
  one_div_le_one_div_of_le (Real.sqrt_pos.mpr hu) (Real.sqrt_le_sqrt huv)

/-- Continuity handles the origin, and the cubic lower bound gives an integrable tail. -/
private theorem integrable_of_cubic_bound (p : ℝ → ℝ) (hp : Continuous p)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < p t) (hlower : ∀ t : ℝ, 0 ≤ t → t ^ 3 ≤ p t) :
    IntegrableOn (fun t => 1 / √(p t)) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun t => 1 / √(p t)) (Ici (0 : ℝ)) :=
    continuousOn_const.div hp.sqrt.continuousOn
      (fun t ht => (Real.sqrt_pos.mpr (hpos t ht)).ne')
  have hnear : IntegrableOn (fun t => 1 / √(p t)) (Icc (0 : ℝ) 1) :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hfar : IntegrableOn (fun t => 1 / √(p t)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) zero_lt_one).mono'
      (measurable_const.div hp.measurable.sqrt).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / √(p t))]
    calc
      1 / √(p t) ≤ 1 / √(t ^ 3) := one_div_sqrt_anti (by positivity) (hlower t ht0.le)
      _ = t ^ (-(3 / 2) : ℝ) := by
        rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul ht0.le, Real.rpow_neg ht0.le]
        norm_num [div_eq_mul_inv]
  apply IntegrableOn.mono_set _ Ioi_subset_Ici_self
  rw [← Icc_union_Ioi_eq_Ici (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hnear.union hfar

theorem kernel_integrable {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IntegrableOn (kernel x y z) (Ioi 0) := by
  refine integrable_of_cubic_bound (fun t => (t + x) * (t + y) * (t + z))
    (by fun_prop) (by intros; positivity) ?_
  intro t ht
  rw [pow_succ, sq]
  gcongr <;> linarith

theorem R_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < R x y z := by
  have hpos : ∀ t ∈ Ioi 0, 0 < kernel x y z t := by
    intro t ht
    change 0 < t at ht
    unfold kernel
    positivity
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] kernel x y z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos t ht).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (kernel_integrable hx hy hz)).mpr ?_
  have hs : Ioi 0 ⊆ Function.support (kernel x y z) := fun t ht => (hpos t ht).ne'
  rw [inter_eq_self_of_subset_right hs]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

theorem R_mono {x y z a b c : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) : R a b c ≤ R x y z := by
  have ha0 := hx.trans_le ha
  have hb0 := hy.trans_le hb
  have hc0 := hz.trans_le hc
  refine setIntegral_mono_on (kernel_integrable ha0 hb0 hc0)
    (kernel_integrable hx hy hz) measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  unfold kernel
  refine one_div_sqrt_anti (by positivity) ?_
  gcongr

theorem R_scale {x y z k : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk : 0 < k) :
    R (k^2*x) (k^2*y) (k^2*z) = R x y z / k := by
  have hd := integral_comp_mul_left_Ioi' (kernel (k^2*x) (k^2*y) (k^2*z)) 0 (pow_pos hk 2)
  rw [mul_zero, smul_eq_mul] at hd
  unfold R
  rw [← hd, ← integral_const_mul, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  dsimp only [kernel]
  rw [show (k^2*t + k^2*x) * (k^2*t + k^2*y) * (k^2*t + k^2*z) =
      (k^3)^2 * ((t + x) * (t + y) * (t + z)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_pos hk 3).le]
  have hs : 0 < √((t + x) * (t + y) * (t + z)) := by positivity
  field_simp

/-- An upper bound for the normalized kernel when either of the last two axes
is at least `M`. At `M = 0` this also dominates the entire family. -/
private def envelope (M t : ℝ) : ℝ :=
  1 / √(1 + t^3 + M^2 * t^2)

private theorem envelope_integrable (M : ℝ) :
    IntegrableOn (envelope M) (Ioi 0) := by
  refine integrable_of_cubic_bound (fun t => 1 + t^3 + M^2 * t^2)
    (by fun_prop) (by intros; positivity) ?_
  intro t _
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))

private theorem envelope_tendsto :
    Tendsto (fun M => ∫ t in Ioi 0, envelope M t) atTop (𝓝 0) := by
  suffices Tendsto (fun M => ∫ t in Ioi 0, envelope M t) atTop
      (𝓝 (∫ _t in Ioi (0 : ℝ), (0 : ℝ))) by simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (envelope 0)
    (.of_forall fun M => (envelope_integrable M).aestronglyMeasurable) ?_
    (envelope_integrable 0) ?_
  · refine .of_forall fun M => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hnonneg : 0 ≤ envelope M t := by unfold envelope; positivity
    rw [Real.norm_of_nonneg hnonneg]
    unfold envelope
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    exact one_div_sqrt_anti (by positivity) (le_add_of_nonneg_right (by positivity))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hpoly : Tendsto (fun M : ℝ => 1 + t^3 + M^2 * t^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).atTop_mul_const
        (pow_pos ht 2))
    exact (Real.tendsto_sqrt_atTop.comp hpoly).const_div_atTop 1

private theorem kernel_le_envelope {a b c M t : ℝ} (habc : a * b * c = 1)
    (hM : M^2 ≤ b^2 + c^2) (ht : 0 ≤ t) :
    kernel (a^2) (b^2) (c^2) t ≤ envelope M t := by
  unfold kernel envelope
  refine one_div_sqrt_anti (by positivity) ?_
  calc
    1 + t^3 + M^2 * t^2 ≤ 1 + t^3 + (b^2 + c^2) * t^2 := by gcongr
    _ ≤ 1 + t^3 + (b^2 + c^2) * t^2 +
        (a^2 * t^2 + (a^2*b^2 + b^2*c^2 + c^2*a^2) * t) :=
      le_add_of_nonneg_right (by positivity)
    _ = (t + a^2) * (t + b^2) * (t + c^2) := by
      rw [show (1 : ℝ) = (a * b * c)^2 by rw [habc, one_pow]]
      ring

theorem grav_decay {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : Plane, x ∈ U → δ ≤ grav x →
      x.2 ≤ M ∧ (x.1 * x.2)⁻¹ ≤ M := by
  obtain ⟨M, hM, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (envelope_tendsto.eventually (gt_mem_nhds hδ))).exists
  refine ⟨M, hM, ?_⟩
  intro x hx hgrav
  have ha : 0 < x.1 := hx.1
  have hb : 0 < x.2 := ha.trans hx.2
  have hc : 0 < (x.1 * x.2)⁻¹ := by positivity
  have hsq : x.2^2 + ((x.1 * x.2)⁻¹)^2 < M^2 := by
    by_contra! hlarge
    apply (not_lt_of_ge hgrav)
    refine lt_of_le_of_lt ?_ hsmall
    refine setIntegral_mono_on (kernel_integrable (pow_pos ha 2) (pow_pos hb 2) (pow_pos hc 2))
      (envelope_integrable M) measurableSet_Ioi ?_
    intro t ht
    exact kernel_le_envelope (mul_inv_cancel₀ (mul_pos ha hb).ne') hlarge (mem_Ioi.mp ht).le
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  constructor
  · exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hsq.le) hM0
  · exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hsq.le) hM0

end Ellipsoid

end

/-! ## Duplication -/

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Ellipsoid

private def dupSubst (x y z s : ℝ) : ℝ :=
  (s + shift (s + x) (s + y) (s + z) - shift x y z) / 4

/-- The square root of the transformed cubic, in terms of the three original roots. -/
private def dupScale (a b c : ℝ) : ℝ :=
  (a + b) * (a + c) * (b + c) / 8

private def dupJac (x y z s : ℝ) : ℝ :=
  dupScale √(s + x) √(s + y) √(s + z) / (√(s + x) * √(s + y) * √(s + z))

private theorem deriv_sqrt_pair {s x y : ℝ} (hx : 0 < s + x) (hy : 0 < s + y) :
    HasDerivAt (fun t => √((t + x) * (t + y)))
      ((√(s + y) ^ 2 + √(s + x) ^ 2) / (2 * (√(s + x) * √(s + y)))) s := by
  simpa only [one_mul, mul_one, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le,
    Real.sqrt_mul hx.le] using
    (((hasDerivAt_id' s).add_const x).fun_mul ((hasDerivAt_id' s).add_const y)).sqrt
      (mul_pos hx hy).ne'

private theorem dupScale_div {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    dupScale a b c / (a * b * c) =
      (1 + ((b ^ 2 + a ^ 2) / (2 * (a * b)) + (c ^ 2 + b ^ 2) / (2 * (b * c)) +
        (a ^ 2 + c ^ 2) / (2 * (c * a)))) / 4 := by
  unfold dupScale
  field_simp
  ring

private theorem hasDerivAt_dupSubst {x y z s : ℝ}
    (hx : 0 < s + x) (hy : 0 < s + y) (hz : 0 < s + z) :
    HasDerivAt (dupSubst x y z) (dupJac x y z s) s := by
  unfold dupJac
  rw [dupScale_div (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy) (Real.sqrt_pos.2 hz)]
  have h := ((deriv_sqrt_pair hx hy).add (deriv_sqrt_pair hy hz)).add (deriv_sqrt_pair hz hx)
  exact (((hasDerivAt_id' s).add h).sub_const (shift x y z)).div_const 4

private theorem dupSubst_range {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    StrictMonoOn (dupSubst x y z) (Ici 0) ∧ dupSubst x y z '' Ioi 0 = Ioi 0 := by
  have hm : MonotoneOn (fun s => shift (s + x) (s + y) (s + z)) (Ici 0) := by
    intro s hs t ht hst
    change 0 ≤ s at hs
    change 0 ≤ t at ht
    dsimp only [shift]
    gcongr
  have hmono : StrictMonoOn (dupSubst x y z) (Ici 0) := by
    intro s hs t ht hst
    unfold dupSubst
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (add_lt_add_of_lt_of_le hst (hm hs ht hst.le)) _) (by norm_num)
  have h0 : dupSubst x y z 0 = 0 := by simp [dupSubst]
  refine ⟨hmono, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact h0.symm.trans_lt (hmono self_mem_Ici (Ioi_subset_Ici_self hs) hs)
  · intro t ht
    change 0 < t at ht
    have ht4 : 0 ≤ 4 * t := by positivity
    have hu : t ≤ dupSubst x y z (4 * t) := by
      have h := hm self_mem_Ici (mem_Ici.mpr ht4) ht4
      simp only [zero_add] at h
      unfold dupSubst
      linarith only [h]
    have hc : Continuous (dupSubst x y z) := by
      unfold dupSubst shift
      fun_prop
    obtain ⟨s, hs, he⟩ := intermediate_value_Ioc ht4 hc.continuousOn
      (show t ∈ Ioc (dupSubst x y z 0) (dupSubst x y z (4 * t)) from ⟨h0.trans_lt ht, hu⟩)
    exact ⟨s, hs.1, he⟩

private theorem sqrt_dup_cubic {x y z s : ℝ}
    (hx : 0 < s + x) (hy : 0 < s + y) (hz : 0 < s + z) :
    √((dupSubst x y z s + (x + shift x y z) / 4) *
      (dupSubst x y z s + (y + shift x y z) / 4) *
      (dupSubst x y z s + (z + shift x y z) / 4)) =
      dupScale √(s + x) √(s + y) √(s + z) := by
  let a := √(s + x)
  let b := √(s + y)
  let c := √(s + z)
  have ha : a ^ 2 = s + x := Real.sq_sqrt hx.le
  have hb : b ^ 2 = s + y := Real.sq_sqrt hy.le
  have hc : c ^ 2 = s + z := Real.sq_sqrt hz.le
  have h : shift (s + x) (s + y) (s + z) = a * b + b * c + c * a := by
    unfold shift
    rw [Real.sqrt_mul hx.le, Real.sqrt_mul hy.le, Real.sqrt_mul hz.le]
  have h₁ : dupSubst x y z s + (x + shift x y z) / 4 = (a + b) * (a + c) / 4 := by
    unfold dupSubst
    rw [h]
    linear_combination -ha / 4
  have h₂ : dupSubst x y z s + (y + shift x y z) / 4 = (a + b) * (b + c) / 4 := by
    unfold dupSubst
    rw [h]
    linear_combination -hb / 4
  have h₃ : dupSubst x y z s + (z + shift x y z) / 4 = (a + c) * (b + c) / 4 := by
    unfold dupSubst
    rw [h]
    linear_combination -hc / 4
  have hp : 0 ≤ dupScale a b c := by
    unfold dupScale a b c
    positivity
  rw [h₁, h₂, h₃, ← Real.sqrt_sq hp]
  congr 1
  unfold dupScale
  ring

private theorem dupJac_smul_kernel {x y z s : ℝ}
    (hx : 0 < s + x) (hy : 0 < s + y) (hz : 0 < s + z) :
    dupJac x y z s • kernel ((x + shift x y z) / 4) ((y + shift x y z) / 4)
      ((z + shift x y z) / 4) (dupSubst x y z s) = kernel x y z s := by
  unfold kernel dupJac
  rw [smul_eq_mul, sqrt_dup_cubic hx hy hz, Real.sqrt_mul (mul_pos hx hy).le,
    Real.sqrt_mul hx.le]
  have hp : 0 < dupScale √(s + x) √(s + y) √(s + z) := by
    unfold dupScale
    positivity
  field_simp

theorem R_dup {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    R x y z = R ((x + shift x y z) / 4) ((y + shift x y z) / 4)
      ((z + shift x y z) / 4) := by
  obtain ⟨hm, him⟩ := dupSubst_range hx hy hz
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (dupSubst x y z) (dupJac x y z s) (Ioi 0) s := by
    intro s hs
    change 0 < s at hs
    exact (hasDerivAt_dupSubst (add_pos hs hx) (add_pos hs hy) (add_pos hs hz)).hasDerivWithinAt
  have hi := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd
    (hm.monotoneOn.mono Ioi_subset_Ici_self)
    (kernel ((x + shift x y z) / 4) ((y + shift x y z) / 4) ((z + shift x y z) / 4))
  rw [him] at hi
  unfold R
  rw [hi]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro s hs
  change 0 < s at hs
  exact (dupJac_smul_kernel (add_pos hs hx) (add_pos hs hy) (add_pos hs hz)).symm

end Ellipsoid

end

/-! ## FreeAxes -/

/-!
Three independent positive semiaxes. Homogeneity transfers the volume-one
midpoint inequality to the log sum, log product and log third axis jointly.
-/
noncomputable section
open Real Set
namespace Ellipsoid

theorem integralLaws : IntegralLaws where
  pos := R_pos
  mono := R_mono
  scale := R_scale
  dup := R_dup

def joint (w : Plane) (t : ℝ) : ℝ := R ((axes w).1^2) ((axes w).2^2) ((exp t)^2)

private def offset (w : Plane) (t : ℝ) : ℝ := (w.2+t)/3

private def reduce (w : Plane) (t : ℝ) : Plane :=
  (w.1-offset w t, w.2-2*offset w t)

private lemma admissible {w : Plane} (hw : w ∈ H) (t : ℝ) : reduce w t ∈ H := by
  rw [mem_H_iff] at hw ⊢
  simp only [reduce]
  linarith

private lemma scaled_axes {w : Plane} (hw : w ∈ H) (t : ℝ) :
    exp (offset w t) • axes (reduce w t) = axes w := by
  let x := axes (reduce w t)
  let k := offset w t
  have hx : x ∈ U := axes_mem (admissible hw t)
  have hk : exp k • x ∈ U := by
    exact ⟨mul_pos (exp_pos k) hx.1, mul_lt_mul_of_pos_left hx.2 (exp_pos k)⟩
  have h := axes_values (admissible hw t)
  have hs : x.1 + x.2 = exp (w.1-k) := h.1
  have hp : x.1 * x.2 = exp (w.2-2*k) := h.2
  have he : chart (exp k • x) = w := by
    apply Prod.ext
    · change log (exp k*x.1 + exp k*x.2) = _
      rw [← mul_add, hs, ← exp_add, log_exp]
      ring
    · change log (exp k*x.1 * (exp k*x.2)) = _
      rw [show exp k*x.1 * (exp k*x.2) = exp k * exp k * (x.1*x.2) by ring, hp,
        ← exp_add, ← exp_add, log_exp]
      ring
  exact (axes_chart hk).symm.trans (congrArg axes he)

private lemma joint_value {w : Plane} (hw : w ∈ H) (t : ℝ) :
    log (joint w t) = log (grav (axes (reduce w t))) - offset w t := by
  let x := axes (reduce w t)
  let k := offset w t
  have hx : x ∈ U := axes_mem (admissible hw t)
  have ha := hx.1
  have hb := ha.trans hx.2
  have hz : exp k * (x.1*x.2)⁻¹ = exp t := by
    have hp : x.1 * x.2 = exp (w.2-2*k) := (axes_values (admissible hw t)).2
    rw [hp, ← exp_neg, ← exp_add]
    congr 1
    dsimp [k,offset]
    ring
  have he : joint w t = grav x / exp k := by
    unfold joint
    rw [← scaled_axes hw t]
    change R ((exp k*x.1)^2) ((exp k*x.2)^2) ((exp t)^2) = _
    rw [← hz, mul_pow, mul_pow, mul_pow]
    exact R_scale (by positivity) (by positivity) (by positivity) (exp_pos k)
  rw [he, log_div (grav_pos integralLaws hx).ne' (exp_pos k).ne', log_exp]

theorem joint_midpoint {u v : Plane} (hu : u ∈ H) (hv : v ∈ H) (t r : ℝ) :
    log (joint u t) + log (joint v r) ≤ 2*log (joint (center u v) ((t+r)/2)) := by
  have h := gravity_midpoint integralLaws (admissible hu t) (admissible hv r)
  have he : reduce (center u v) ((t+r)/2) = center (reduce u t) (reduce v r) := by
    ext <;> simp only [reduce,center,offset] <;> ring
  rw [joint_value hu, joint_value hv, joint_value (center_mem hu hv), he]
  have hf : 2*offset (center u v) ((t+r)/2) = offset u t + offset v r := by
    simp only [center,offset]
    ring
  linarith

end Ellipsoid

end

/-! ## Smooth -/

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Ellipsoid

open scoped ContDiff

/- Pull all decay at infinity out of the kernel. The remaining dependence
on t is through a parameter in [0,1], including its limit at infinity. -/
private def decay (t : ℝ) : ℝ := (t + 1) ^ (-(3 / 2 : ℝ))

private def param (t : ℝ) : ℝ := (t + 1)⁻¹

private theorem decay_integrable : Integrable decay (volume.restrict (Ioi 0)) :=
  integrableOn_add_rpow_Ioi_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
    (by norm_num : -(1 : ℝ) < 0)

private theorem param_mem {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) : param t ∈ Icc (0 : ℝ) 1 := by
  have ht' : 0 < t := ht
  exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (le_add_of_nonneg_left ht'.le)⟩

private theorem open_domain : IsOpen U :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)

section Integral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def SmoothFamily (f : Plane × ℝ → E) : Prop :=
  ∀ x ∈ U, ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (x, u)

private def planeDeriv (f : Plane × ℝ → E) (p : Plane × ℝ) : Plane →L[ℝ] E :=
  fderiv ℝ (fun y => f (y, p.2)) p.1

private def weightedIntegral (f : Plane × ℝ → E) (x : Plane) : E :=
  ∫ t in Ioi (0 : ℝ), decay t • f (x, param t)

variable {f : Plane × ℝ → E}

private theorem SmoothFamily.derivative_family (hf : SmoothFamily f) :
    SmoothFamily (planeDeriv f) := by
  intro x hx u hu
  refine ContDiffAt.fderiv (f := fun (p : Plane × ℝ) (y : Plane) => f (y, p.2))
    (g := Prod.fst) ?_ contDiffAt_fst (by simp : ∞ + 1 ≤ ∞)
  exact (hf x hx u hu).comp ((x, u), x) (contDiffAt_snd.prodMk contDiffAt_fst.snd)

private theorem SmoothFamily.integrable (hf : SmoothFamily f) {x : Plane} (hx : x ∈ U) :
    Integrable (fun t => decay t • f (x, param t)) (volume.restrict (Ioi (0 : ℝ))) := by
  have hc : ContinuousOn (fun u => f (x, u)) (Icc (0 : ℝ) 1) := by
    intro u hu
    exact ((hf x hx u hu).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hp : ContinuousOn param (Ioi (0 : ℝ)) := by
    intro t ht
    have ht' : 0 < t := ht
    exact ((continuousAt_id.add continuousAt_const).inv₀
      (by change t + 1 ≠ 0; positivity)).continuousWithinAt
  refine decay_integrable.smul_bdd (f := fun t => f (x, param t)) C
    ((hc.comp hp (fun _ ht => param_mem ht)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hC _ (param_mem ht)

/-- Differentiate in the plane variables. A compact neighborhood times
[0,1] gives one bound for all the derivatives used in this step. -/
private theorem SmoothFamily.hasFDerivAt (hf : SmoothFamily f) {x : Plane} (hx : x ∈ U) :
    HasFDerivAt (weightedIntegral f) (weightedIntegral (planeDeriv f) x) x := by
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset open_domain hx
  have hd : SmoothFamily (planeDeriv f) := hf.derivative_family
  have hc : ContinuousOn (planeDeriv f) (K ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨y, u⟩ ⟨hy, hu⟩
    exact (hd y (hKU hy) u hu).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => decay t • f (y, param t))
    (F' := fun y t => decay t • planeDeriv f (y, param t))
    (mem_interior_iff_mem_nhds.mp hxK) ?_ (hf.integrable hx)
    (hd.integrable hx).aestronglyMeasurable ?_ (decay_integrable.norm.mul_const C) ?_
  · filter_upwards [open_domain.mem_nhds hx] with y hy
    exact (hf.integrable hy).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (y, param t) ⟨hy, param_mem ht⟩) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    have h : ContDiffAt ℝ ∞ (fun z => f (z, param t)) y :=
      (hf y (hKU hy) _ (param_mem ht)).comp y (contDiffAt_id.prodMk contDiffAt_const)
    exact (h.differentiableAt (by simp)).hasFDerivAt.const_smul (decay t)

/-- The derivative is again an integral of the same form, now taking
values in a space of continuous linear maps. -/
private theorem SmoothFamily.contDiffAt (hf : SmoothFamily f) {x : Plane} (hx : x ∈ U)
    (n : ℕ) : ContDiffAt ℝ n (weightedIntegral f) x := by
  induction n generalizing E with
  | zero =>
    apply contDiffAt_zero.2
    refine ⟨U, open_domain.mem_nhds hx, fun y hy => ?_⟩
    exact (hf.hasFDerivAt hy).continuousAt.continuousWithinAt
  | succ n ih =>
    apply (contDiffAt_succ_iff_hasFDerivAt (n := n)).2
    exact ⟨weightedIntegral (planeDeriv f),
      ⟨U, open_domain.mem_nhds hx, fun _ hy => hf.hasFDerivAt hy⟩, ih hf.derivative_family⟩

end Integral

private def factor (a u : ℝ) : ℝ := 1 - u + u * a

private theorem factor_pos {a u : ℝ} (ha : 0 < a) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < factor a u := by
  rcases hu.1.eq_or_lt with h | h
  · simp [factor, ← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2) (mul_pos h ha)

private def normalized (p : Plane × ℝ) : ℝ :=
  1 / √(factor (p.1.1 ^ 2) p.2 * factor (p.1.2 ^ 2) p.2 *
    factor (((p.1.1 * p.1.2)⁻¹) ^ 2) p.2)

private theorem normalized_smooth : SmoothFamily normalized := by
  intro x hx u hu
  have h1 : 0 < x.1 := hx.1
  have h2 : 0 < x.2 := h1.trans hx.2
  have hprod := mul_pos h1 h2
  have hrad := mul_pos (mul_pos (factor_pos (pow_pos h1 2) hu) (factor_pos (pow_pos h2 2) hu))
    (factor_pos (pow_pos (inv_pos.mpr hprod) 2) hu)
  unfold normalized
  refine contDiffAt_const.fun_div (ContDiffAt.sqrt ?_ hrad.ne') (Real.sqrt_pos.mpr hrad).ne'
  unfold factor
  fun_prop (disch := exact hprod.ne')

private theorem decay_eq {t : ℝ} (ht : 0 < t) :
    decay t = 1 / √((t + 1) ^ 3) := by
  have h : 0 ≤ t + 1 := by positivity
  rw [decay, Real.rpow_neg h, one_div, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul h 3]
  norm_num [div_eq_mul_inv]

private theorem kernel_eq {t : ℝ} (ht : 0 < t) (a b c : ℝ) :
    kernel a b c t =
      decay t * (1 / √(factor a (param t) * factor b (param t) * factor c (param t))) := by
  have hf (z : ℝ) : t + z = (t + 1) * factor z (param t) := by
    unfold factor param
    field_simp
    ring
  have h : (t + a) * (t + b) * (t + c) =
      (t + 1) ^ 3 * (factor a (param t) * factor b (param t) * factor c (param t)) := by
    rw [hf a, hf b, hf c]
    ring
  rw [kernel, h, Real.sqrt_mul (by positivity), decay_eq ht, div_mul_div_comm, one_mul]

private theorem grav_eq : grav = weightedIntegral normalized := by
  funext x
  unfold grav R weightedIntegral
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact kernel_eq ht _ _ _

theorem grav_smooth {x : Plane} (hx : x ∈ U) : ContDiffAt ℝ 2 grav x := by
  rw [grav_eq]
  exact normalized_smooth.contDiffAt hx 2

end Ellipsoid

#print axioms Ellipsoid.grav_smooth

end

/-! ## Rotation -/

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Ellipsoid

/-- A local first derivative formula for F suffices to differentiate log F twice. -/
private theorem log_second_value {F G : ℝ → ℝ} {L : ℝ}
    (hF : 0 < F 0) (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (G t) t)
    (hdd : HasDerivAt G L 0) :
    deriv (deriv (fun t => Real.log (F t))) 0 = (L * F 0 - G 0 * G 0) / F 0^2 := by
  have hd0 := hd.self_of_nhds
  have heq : deriv (fun t => Real.log (F t)) =ᶠ[𝓝 (0 : ℝ)] fun t => G t / F t := by
    filter_upwards [hd, hd0.continuousAt.eventually_ne hF.ne'] with t ht hne
    exact (ht.log hne).deriv
  rw [heq.deriv_eq, (hdd.fun_div hd0 hF.ne').deriv]

/-- A weighted variance estimate. The second summand may be zero. -/
private lemma variance_floor {a b h : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hh : 0 < h)
    (m n p : ℝ) :
    a*n + h / ((a+b+h)*(a+b)) * (a*m+b*(-p))^2 ≤
      (a+b+h) * (((a*(m^2+n)+b*(-p)^2)*(a+b+h) -
        (a*m+b*(-p))*(a*m+b*(-p))) / (a+b+h)^2) := by
  have hk : 0 < a+b := by positivity
  have hf : 0 < a+b+h := by positivity
  rw [← sub_nonneg]
  have he :
      (a+b+h) * (((a*(m^2+n)+b*(-p)^2)*(a+b+h) -
        (a*m+b*(-p))*(a*m+b*(-p))) / (a+b+h)^2) -
      (a*n + h / ((a+b+h)*(a+b)) * (a*m+b*(-p))^2) = a*b*(m+p)^2/(a+b) := by
    field_simp
    ring
  rw [he]
  positivity

def stretch (d : Plane) : ℝ := d.2 - 2*d.1

def rate (k e : ℝ) (d : Plane) : ℝ := e*stretch d - k*(2*d.1)

def kappa (A : ℝ) (w : Plane) :=
  let X := (exp w.1)^2
  let Y := 4*exp w.2
  A/(X-Y) * (X*Y/(X-Y)^2)

def coupling (A : ℝ) (w : Plane) :=
  let X := (exp w.1)^2
  let Y := 4*exp w.2
  A/(X-Y) * (Y/(X-Y))

set_option maxHeartbeats 800000 in
/-- Along a line write x = exp(u)² and y = 4 exp(v), with constant growth rates p
and r. The logarithmic derivative m of A / (x - y) has derivative
x y (p - r)² / (x - y)². If p = r then m = -p. -/
private theorem rotation_line {A B h p r : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hh : 0 < h)
    {x y : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (x t * p) t)
    (hy : ∀ t, HasDerivAt y (y t * r) t) (hy0 : 0 < y 0) (hxy : y 0 < x 0) :
    let a := A / (x 0 - y 0)
    let k := a + B / x 0
    let e := a * (y 0/(x 0-y 0))
    a * (x 0*y 0/(x 0-y 0)^2) * (r-p)^2 +
      h / ((k+h)*k) * (e*(r-p)-k*p)^2 ≤
      (k+h) * deriv (deriv (fun t => Real.log (A / (x t - y t) + B / x t + h))) 0 := by
  let a := fun t => A / (x t - y t)
  let b := fun t => B / x t
  let m := fun t => (y t * r - x t * p) / (x t - y t)
  let n := x 0 * y 0 * (p - r) ^ 2 / (x 0 - y 0) ^ 2
  have hx0 := hy0.trans hxy
  have hD := sub_pos.mpr hxy
  have ha (t : ℝ) (ht : x t - y t ≠ 0) : HasDerivAt a (a t * m t) t := by
    refine ((hasDerivAt_const t A).fun_div ((hx t).fun_sub (hy t)) ht).congr_deriv ?_
    dsimp only [a, m]
    rw [div_mul_div_comm, pow_two]
    ring
  have hb (t : ℝ) (ht : x t ≠ 0) : HasDerivAt b (b t * (-p)) t := by
    refine ((hasDerivAt_const t B).fun_div (hx t) ht).congr_deriv ?_
    dsimp only [b]
    rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 ht) ht]
    ring
  have hm : HasDerivAt m n 0 := by
    have ht := ((hy 0).mul_const r).fun_sub ((hx 0).mul_const p)
    refine (ht.fun_div ((hx 0).fun_sub (hy 0)) hD.ne').congr_deriv ?_
    dsimp only [n]
    ring
  have ha0 : 0 < a 0 := div_pos hA hD
  have hb0 : 0 ≤ b 0 := div_nonneg hB hx0.le
  let F := fun t => a t + b t + h
  let G := fun t => a t * m t + b t * (-p)
  have hF : 0 < F 0 := add_pos (add_pos_of_pos_of_nonneg ha0 hb0) hh
  have hG : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (G t) t := by
    filter_upwards [((hx 0).fun_sub (hy 0)).continuousAt.eventually_ne hD.ne',
      (hx 0).continuousAt.eventually_ne hx0.ne'] with t ht ht'
    exact ((ha t ht).fun_add (hb t ht')).add_const h
  have hL : HasDerivAt G (a 0 * (m 0 ^ 2 + n) + b 0 * (-p) ^ 2) 0 := by
    refine (((ha 0 hD.ne').fun_mul hm).fun_add ((hb 0 hx0.ne').mul_const (-p))).congr_deriv ?_
    ring
  have he : a 0 * (y 0/(x 0-y 0)) * (r-p) - (a 0+b 0)*p = a 0*m 0+b 0*(-p) := by
    unfold m
    field_simp
    ring
  have he' : (x 0*y 0/(x 0-y 0)^2) * (r-p)^2 = n := by
    unfold n
    ring
  change a 0 * (x 0*y 0/(x 0-y 0)^2) * (r-p)^2 +
    h / ((a 0+b 0+h)*(a 0+b 0)) *
      (a 0 * (y 0/(x 0-y 0)) * (r-p) - (a 0+b 0)*p)^2 ≤
    (a 0+b 0+h) * deriv (deriv (fun t => log (F t))) 0
  rw [log_second_value hF hG hL, he, mul_assoc (a 0) _ ((r-p)^2), he']
  exact variance_floor ha0 hb0 hh _ _ _

theorem rot_floor {A B h : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hh : 0 < h)
    {w : Plane} (hw : w ∈ H) (d : Plane) :
    kappa A w * (stretch d)^2 +
        h / ((rot A B w+h)*rot A B w) * (rate (rot A B w) (coupling A w) d)^2 ≤
      (rot A B w+h) * fderiv ℝ (fderiv ℝ (fun v => log (rot A B v+h))) w d d := by
  have hc := ((rot_smooth A B hw).add (contDiffAt_const (c := h))).log
    (add_pos (rot_pos hA hB hw) hh).ne'
  rw [← line_second_zero d hc]
  let x : ℝ → ℝ := fun t => (exp (w.1 + t * d.1)) ^ 2
  let y : ℝ → ℝ := fun t => 4 * exp (w.2 + t * d.2)
  have hx (t : ℝ) : HasDerivAt x (x t * (2 * d.1)) t := by
    have hu : HasDerivAt (fun s => w.1 + s * d.1) d.1 t :=
      (hasDerivAt_mul_const d.1).const_add w.1
    refine (hu.exp.fun_pow 2).congr_deriv ?_
    norm_num [x]
    ring
  have hy (t : ℝ) : HasDerivAt y (y t * d.2) t := by
    have hv : HasDerivAt (fun s => w.2 + s * d.2) d.2 t :=
      (hasDerivAt_mul_const d.2).const_add w.2
    refine (hv.exp.const_mul 4).congr_deriv ?_
    exact (mul_assoc _ _ _).symm
  have hy0 : 0 < y 0 := by unfold y; positivity
  have hxy : y 0 < x 0 := by simpa [x, y, H] using hw
  have he := rotation_line hA hB hh hx hy hy0 hxy
  simpa only [x,y,kappa,coupling,stretch,rate,rot,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul,zero_mul,add_zero] using he

theorem rot_curvature {A B h : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hh : 0 < h)
    {w : Plane} (hw : w ∈ H) :
    positiveHessian (fun v => log (rot A B v+h)) w := by
  intro d hd
  have hk := rot_pos hA hB hw
  have hf := add_pos hk hh
  have hm : 0 < kappa A w := by
    have hD : 0 < (exp w.1)^2 - 4*exp w.2 := sub_pos.mpr hw
    simp only [kappa]
    positivity
  apply pos_of_mul_pos_right _ hf.le
  apply lt_of_lt_of_le _ (rot_floor hA hB hh hw d)
  by_cases he : stretch d = 0
  · have hp : 2*d.1 ≠ 0 := by
      intro hz
      apply hd
      unfold stretch at he
      exact Prod.ext (by change d.1 = 0; linarith) (by change d.2 = 0; linarith)
    have ht : rate (rot A B w) (coupling A w) d ≠ 0 := by
      rw [rate,he,mul_zero,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hk.ne' hp)
    exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (by positivity) (sq_pos_of_ne_zero ht))
  · exact add_pos_of_pos_of_nonneg (mul_pos hm (sq_pos_of_ne_zero he)) (by positivity)

end Ellipsoid

#print axioms Ellipsoid.rot_curvature

end

/-! ## Minimum -/

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Ellipsoid

/-- Multiplying through by the square of the scale removes the kinetic denominators. -/
private theorem scaled_energy_le {A B : ℝ} {x : Plane} (hx : x ∈ U)
    {k : ℝ} (hk : 1 ≤ k) (hscale : grav x / k ≤ grav (k • x)) :
    k ^ 2 * energy A B (k • x) + k * (2 * grav x) ≤ kin A B x := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hdiff : 0 < x.2 - x.1 := sub_pos.mpr hx.2
  have hsum : 0 < x.2 + x.1 := add_pos (hx.1.trans hx.2) hx.1
  have hkin : k ^ 2 * kin A B (k • x) = kin A B x := by
    simp only [kin, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_sub, ← mul_add]
    rw [mul_add]
    congr 1 <;> field_simp
  have hg := (div_le_iff₀ hk0).mp hscale
  unfold energy
  linarith only [hkin, mul_le_mul_of_nonneg_left hg hk0.le]

theorem stationary_neg_aux {A B : ℝ} {x : Plane} (hx : x ∈ U) (hs : stationary A B x)
    (hpos : 0 < grav x)
    (hscale : ∀ k : ℝ, 1 ≤ k → grav x / k ≤ grav (k • x)) :
    energy A B x < 0 := by
  have hpath : HasDerivAt (fun k : ℝ => energy A B (k • x)) 0 1 := by
    unfold stationary at hs
    exact hs.comp_hasDerivAt_of_eq 1 ((hasDerivAt_id' (1 : ℝ)).smul_const x) (one_smul ℝ x).symm
  let f := fun k : ℝ => k ^ 2 * energy A B (k • x) + k * (2 * grav x)
  have hf : HasDerivAt f (2 * energy A B x + 2 * grav x) 1 := by
    have hid := hasDerivAt_id' (1 : ℝ)
    simpa [f] using ((hid.fun_pow 2).fun_mul hpath).fun_add (hid.mul_const (2 * grav x))
  have hf1 : f 1 = kin A B x := by simp [f, energy]
  have hd : 2 * energy A B x + 2 * grav x ≤ 0 := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hgt : 1 < k := hk
    rw [slope_def_field, hf1]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (scaled_energy_le hx hgt.le (hscale k hgt.le))) (sub_nonneg.mpr hgt.le)
  linarith

private theorem trial_mem : ((1, 2) : Plane) ∈ U := by
  norm_num [U]

private theorem exists_negative_energy {A B : ℝ} (hpos : 0 < grav (1, 2))
    (hscale : ∀ k : ℝ, 1 ≤ k → grav (1, 2) / k ≤ grav (k • ((1, 2) : Plane))) :
    ∃ y ∈ U, energy A B y < 0 := by
  let p : Plane := (1, 2)
  obtain ⟨k, hk⟩ := exists_gt (max 1 (kin A B p / (2 * grav p)))
  obtain ⟨hk1, hk2⟩ := max_lt_iff.mp hk
  have hk0 := zero_lt_one.trans hk1
  have hkkin := (div_lt_iff₀ (show 0 < 2 * grav p from mul_pos two_pos hpos)).mp hk2
  have hmem : k • p ∈ U :=
    ⟨mul_pos hk0 trial_mem.1, mul_lt_mul_of_pos_left trial_mem.2 hk0⟩
  refine ⟨k • p, hmem, ?_⟩
  have hle := scaled_energy_le (A := A) (B := B) trial_mem hk1.le (hscale k hk1.le)
  exact neg_of_mul_neg_right ((add_lt_iff_neg_right _).mp (hle.trans_lt hkkin)) (sq_nonneg k)

/-- The volume constraint bounds the radicand below by both 1 and t³.
Comparing with a fixed point of U then gives an integrable majorant. -/
private theorem kernel_le_trial {x : Plane} (hx : x ∈ U) {t : ℝ} (ht : 0 < t) :
    kernel (x.1 ^ 2) (x.2 ^ 2) (((x.1 * x.2)⁻¹) ^ 2) t ≤
      4 * kernel (1 ^ 2) (2 ^ 2) (((1 * 2)⁻¹) ^ 2) t := by
  let D := (t + x.1 ^ 2) * (t + x.2 ^ 2) * (t + ((x.1 * x.2)⁻¹) ^ 2)
  have hprod : x.1 * x.2 ≠ 0 := (mul_pos hx.1 (hx.1.trans hx.2)).ne'
  have h1 : 1 ≤ D := by
    calc
      (1 : ℝ) = x.1 ^ 2 * x.2 ^ 2 * ((x.1 * x.2)⁻¹) ^ 2 := by
        rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hprod, one_pow]
      _ ≤ D := by
        unfold D
        gcongr <;> exact le_add_of_nonneg_left ht.le
  have ht3 : t * t * t ≤ D := by
    unfold D
    gcongr <;> exact le_add_of_nonneg_right (sq_nonneg _)
  have hD : (t + 1 ^ 2) * (t + 2 ^ 2) * (t + ((1 * 2)⁻¹) ^ 2) ≤ 4 ^ 2 * D := by
    -- (t + 1)(t - 1)² ≥ 0 gives t² + t ≤ t³ + 1.
    have hpoly := mul_nonneg (show 0 ≤ t + 1 by positivity) (sq_nonneg (t - 1))
    norm_num
    linarith only [h1, ht3, hpoly]
  have hs := Real.sqrt_le_sqrt hD
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] at hs
  unfold kernel
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hs

private theorem grav_le_trial (hpos : ∀ x ∈ U, 0 < grav x) (x : Plane) (hx : x ∈ U) :
    grav x ≤ 4 * grav (1, 2) := by
  have hi := hpos x hx
  have hj := hpos _ trial_mem
  unfold grav R at hi hj ⊢
  rw [← integral_const_mul]
  refine setIntegral_mono_on (Integrable.of_integral_ne_zero hi.ne')
    ((Integrable.of_integral_ne_zero hj.ne').const_mul 4) measurableSet_Ioi ?_
  exact fun _ ht => kernel_le_trial hx ht

/-- Closed polynomial constraints keep the negative sublevel away from both a = 0
and a = b. This gives a compact set contained entirely in the domain of continuity. -/
private theorem compact_cover {A B E : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hE : E < 0)
    (hdecay : ∀ {δ : ℝ}, 0 < δ → ∃ M : ℝ, 1 ≤ M ∧ ∀ x : Plane, x ∈ U →
      δ ≤ grav x → x.2 ≤ M ∧ (x.1 * x.2)⁻¹ ≤ M)
    (hpos : ∀ x ∈ U, 0 < grav x) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ U ∧ ∀ x ∈ U, energy A B x ≤ E → x ∈ K := by
  obtain ⟨M, _, hM⟩ := hdecay (div_pos (neg_pos.mpr hE) two_pos)
  let C := 8 * grav (1, 2)
  let K := Icc ((0, 0) : Plane) (M, M) ∩
    {x : Plane | 1 ≤ M * (x.1 * x.2)} ∩
    {x : Plane | x.1 ≤ x.2} ∩
    {x : Plane | A ≤ C * (x.2 - x.1) ^ 2}
  refine ⟨K, ?_, ?_, ?_⟩
  · unfold K
    refine IsCompact.inter_right (IsCompact.inter_right (isCompact_Icc.inter_right ?_) ?_) ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_fst continuous_snd
    · exact isClosed_le continuous_const (by fun_prop)
  · rintro x ⟨⟨⟨hbox, hp⟩, hab⟩, hgap⟩
    refine ⟨lt_of_le_of_ne hbox.1.1 ?_, lt_of_le_of_ne hab ?_⟩
    · intro h
      change 0 = x.1 at h
      change 1 ≤ M * (x.1 * x.2) at hp
      rw [← h, zero_mul, mul_zero] at hp
      exact zero_lt_one.not_ge hp
    · intro h
      change A ≤ C * (x.2 - x.1) ^ 2 at hgap
      simp [h] at hgap
      exact hA.not_ge hgap
  · intro x hx he
    have hb := hx.1.trans hx.2
    have hterm : 0 ≤ B / (x.2 + x.1) ^ 2 := div_nonneg hB (sq_nonneg _)
    have hgap : 0 < (x.2 - x.1) ^ 2 := pow_pos (sub_pos.mpr hx.2) _
    unfold energy kin at he
    have hg : -E / 2 ≤ grav x := by
      linarith only [he, hterm, div_pos hA hgap]
    obtain ⟨hbM, hpM⟩ := hM x hx hg
    have hkin : A / (x.2 - x.1) ^ 2 ≤ C := by
      unfold C
      linarith only [he, hterm, hE, grav_le_trial hpos x hx]
    have hbox : x ∈ Icc ((0, 0) : Plane) (M, M) :=
      ⟨⟨hx.1.le, hb.le⟩, ⟨hx.2.le.trans hbM, hbM⟩⟩
    have hp := (inv_le_iff_one_le_mul₀ (mul_pos hx.1 hb)).mp hpM
    exact ⟨⟨⟨hbox, hp⟩, hx.2.le⟩, (div_le_iff₀ hgap).mp hkin⟩

theorem minimum_aux {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hcont : ContinuousOn (energy A B) U)
    (hdecay : ∀ {δ : ℝ}, 0 < δ → ∃ M : ℝ, 1 ≤ M ∧ ∀ x : Plane, x ∈ U →
      δ ≤ grav x → x.2 ≤ M ∧ (x.1 * x.2)⁻¹ ≤ M)
    (hpos : ∀ x ∈ U, 0 < grav x)
    (hscale : ∀ x ∈ U, ∀ k : ℝ, 1 ≤ k → grav x / k ≤ grav (k • x)) :
    ∃ x ∈ U, energy A B x < 0 ∧ ∀ y ∈ U, energy A B x ≤ energy A B y := by
  obtain ⟨p, hp, hneg⟩ := exists_negative_energy (A := A) (B := B)
    (hpos _ trial_mem) (hscale _ trial_mem)
  obtain ⟨K, hc, hsub, hcover⟩ := compact_cover hA hB hneg hdecay hpos
  have hpK := hcover p hp le_rfl
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨p, hpK⟩ (hcont.mono hsub)
  have hxp := isMinOn_iff.mp hmin p hpK
  refine ⟨x, hsub hx, hxp.trans_lt hneg, ?_⟩
  intro y hy
  rcases le_total (energy A B y) (energy A B p) with h | h
  · exact isMinOn_iff.mp hmin y (hcover y hy h)
  · exact hxp.trans h

end Ellipsoid

end

/-! ## Theorem -/

/-! Complete statement for the volume-normalized real energy. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

theorem analysisLaws : AnalysisLaws where
  toIntegralLaws := integralLaws
  smooth := grav_smooth
  curvature := rot_curvature

theorem minimum_exists {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ x ∈ U, energy A B x < 0 ∧ ∀ y ∈ U, energy A B x ≤ energy A B y := by
  have hc : ContinuousOn (energy A B) U :=
    fun _ hx => (smooth_energy analysisLaws A B hx).continuousAt.continuousWithinAt
  exact minimum_aux hA hB hc grav_decay (fun _ hx => grav_pos integralLaws hx)
    (grav_scale_lower integralLaws)

theorem minimum_stationary {A B : ℝ} {x : Plane} (hx : x ∈ U)
    (hm : ∀ y ∈ U, energy A B x ≤ energy A B y) : stationary A B x := by
  have hl : IsLocalMin (energy A B) x := by
    filter_upwards [open_U.mem_nhds hx] with y hy
    exact hm y hy
  have hd := ((smooth_energy analysisLaws A B hx).differentiableAt (by norm_num)).hasFDerivAt
  rw [hl.fderiv_eq_zero] at hd
  exact hd

theorem stationary_properties {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {x : Plane} (hx : x ∈ U) (hs : stationary A B x) :
    energy A B x < 0 ∧ positiveHessian (energy A B) x ∧
      ∀ y ∈ U, y ≠ x → energy A B x < energy A B y := by
  have hn := stationary_neg_aux hx hs (grav_pos integralLaws hx) (grav_scale_lower integralLaws x hx)
  exact ⟨hn, strict_minimum analysisLaws hA hB hx hs hn⟩

/-- Riemann, Art. 9. The order of the polar axis is unrestricted. -/
theorem riemann {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    (∃! x : Plane, x ∈ U ∧ stationary A B x) ∧
    ∀ x ∈ U, ContDiffAt ℝ 2 (energy A B) x ∧
      (stationary A B x → energy A B x < 0 ∧ positiveHessian (energy A B) x ∧
        ∀ y ∈ U, y ≠ x → energy A B x < energy A B y) := by
  refine ⟨?_, fun _ hx => ⟨smooth_energy analysisLaws A B hx,
    stationary_properties hA hB hx⟩⟩
  obtain ⟨x, hx, _, hm⟩ := minimum_exists hA hB
  refine ⟨x, ⟨hx, minimum_stationary hx hm⟩, ?_⟩
  rintro y ⟨hy,hs⟩
  by_contra hne
  exact (not_lt_of_ge (hm y hy)) ((stationary_properties hA hB hy hs).2.2 x hx (Ne.symm hne))

end Ellipsoid

end

/-! ## RefereeIndependentCheck -/

/-!
Standalone statement of Question 10 in the original two real variables.
The energy, criticality, second variation and domain are written out again.
The proof below must match them by definitional reduction alone.
-/
noncomputable section
open Set MeasureTheory

theorem fluid_ellipsoids_question_10 (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    let U : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.1 < x.2}
    let G : (ℝ × ℝ) → ℝ := fun x =>
      A / (x.2 - x.1)^2 + B / (x.2 + x.1)^2 -
        2 * ∫ t in Ioi (0 : ℝ), 1 / Real.sqrt ((t + x.1^2) * (t + x.2^2) *
          (t + ((x.1 * x.2)⁻¹)^2))
    (∃! x : ℝ × ℝ, x ∈ U ∧ HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) x) ∧
    ∀ x ∈ U, ContDiffAt ℝ 2 G x ∧
      (HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) x →
        G x < 0 ∧
        (∀ d : ℝ × ℝ, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) x d d) ∧
        ∀ y ∈ U, y ≠ x → G x < G y) := by
  exact Ellipsoid.riemann hA hB

#print axioms fluid_ellipsoids_question_10
#print axioms Ellipsoid.riemann

end

/-! ## Force -/

/-! The actual integrals occurring in Riemann's two critical equations. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Ellipsoid

def density (x y t : ℝ) : ℝ := kernel (x^2) (y^2) (((x*y)⁻¹)^2) t

def partialDensity (x y t : ℝ) : ℝ :=
  (x^2 / (t+x^2) - ((x*y)⁻¹)^2 / (t+((x*y)⁻¹)^2)) / x * density x y t

def force (x y : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), partialDensity x y t

theorem partialDensity_identity {x y t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    partialDensity x y t =
    (x^2 - ((x*y)⁻¹)^2) * t / (x * (t+x^2) * (t+((x*y)⁻¹)^2)) * density x y t := by
  unfold partialDensity
  congr 1
  have hx' : 0 < t + x^2 := by positivity
  have hc' : 0 < t + ((x*y)⁻¹)^2 := by positivity
  field_simp
  ring

lemma reciprocal_sqrt_deriv {f : ℝ → ℝ} {x r : ℝ}
    (h : HasDerivAt f (2*f x*r) x) (hp : 0 < f x) :
    HasDerivAt (fun a => 1 / √(f a)) (-(r * (1 / √(f x)))) x := by
  have hs := Real.sqrt_pos.mpr hp
  refine ((hasDerivAt_const x (1 : ℝ)).fun_div (h.sqrt hp.ne') hs.ne').congr_deriv ?_
  field_simp
  nlinarith only [congrArg (fun z : ℝ => r*z) (Real.sq_sqrt hp.le)]

set_option maxHeartbeats 800000 in
theorem density_deriv {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun a => density a y t) (-partialDensity x y t) x := by
  let c := fun a : ℝ => (a*y)⁻¹
  have hc : HasDerivAt c (-(c x) / x) x := by
    refine (((hasDerivAt_id' x).mul_const y).inv (mul_pos hx hy).ne').congr_deriv ?_
    dsimp only [c]
    field_simp
  let f := fun a : ℝ => (t+a^2) * (t+y^2) * (t+c a^2)
  apply reciprocal_sqrt_deriv (f := f)
    (r := (x^2 / (t+x^2) - c x^2 / (t+c x^2)) / x)
  · have h1 : 0 < t+x^2 := by positivity
    have h2 : 0 < t+c x^2 := by positivity
    refine (((((hasDerivAt_id' x).pow 2).const_add t).mul_const (t+y^2)).fun_mul
      ((hc.pow 2).const_add t)).congr_deriv ?_
    dsimp only [f]
    norm_num
    field_simp
    ring
  · unfold f
    positivity

private lemma partial_bound {x y a t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (ha : a ∈ Ioo (x/2) (2*x)) :
    ‖-partialDensity a y t‖ ≤ (2/x) * kernel ((x/2)^2) (y^2) (((2*x*y)⁻¹)^2) t := by
  have ha0 := lt_trans (by positivity : 0 < x/2) ha.1
  have hfrac (z : ℝ) : 0 ≤ z^2 / (t+z^2) ∧ z^2 / (t+z^2) ≤ 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left ht.le)⟩
  have hq : |a^2 / (t+a^2) - ((a*y)⁻¹)^2 / (t+((a*y)⁻¹)^2)| ≤ 1 := by
    obtain ⟨h1,h2⟩ := hfrac a
    obtain ⟨h3,h4⟩ := hfrac ((a*y)⁻¹)
    rw [abs_le]
    constructor <;> linarith
  have hd : 0 < density a y t := by unfold density kernel; positivity
  rw [norm_neg, Real.norm_eq_abs, partialDensity, abs_mul, abs_div, abs_of_pos ha0, abs_of_pos hd]
  apply mul_le_mul _ _ hd.le (by positivity)
  · rw [div_le_div_iff₀ ha0 hx]
    nlinarith [ha.1]
  · have h1 : (x/2)^2 ≤ a^2 := pow_le_pow_left₀ (by positivity) ha.1.le _
    have h2 : ((2*x*y)⁻¹)^2 ≤ ((a*y)⁻¹)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (mul_le_mul_of_nonneg_right ha.2.le hy.le)
    unfold density kernel
    apply one_div_le_one_div_of_le (by positivity)
    gcongr

theorem grav_first {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun a => grav (a,y)) (-force x y) x := by
  have hs : Ioo (x/2) (2*x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have h0 := kernel_integrable (pow_pos hx 2) (pow_pos hy 2)
    (pow_pos (inv_pos.mpr (mul_pos hx hy)) 2)
  have h1 := kernel_integrable (pow_pos (by positivity : 0 < x/2) 2) (pow_pos hy 2)
    (pow_pos (inv_pos.mpr (by positivity : 0 < 2*x*y)) 2)
  have res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a => density a y) (F' := fun a t => -partialDensity a y t)
    hs (by
      filter_upwards with a
      unfold density kernel
      exact Measurable.aestronglyMeasurable (by fun_prop))
    h0 (by
      unfold partialDensity density kernel
      exact Measurable.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact fun _ ha => partial_bound hx hy (mem_Ioi.mp ht) ha)
    (h1.const_mul (2/x))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact fun _ ha => density_deriv (lt_trans (by positivity : 0 < x/2) ha.1) hy (mem_Ioi.mp ht))
  have h := res.2
  rw [integral_neg] at h
  exact h

theorem grav_swap (x y : ℝ) : grav (x,y) = grav (y,x) := by
  simp only [grav, R, kernel, mul_comm x y, mul_comm (_ + x^2) (_ + y^2)]

theorem grav_second {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun b => grav (x,b)) (-force y x) y := by
  simpa only [grav_swap x] using grav_first hy hx

end Ellipsoid

end

/-! ## Parameter -/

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

end

/-! ## Bijection -/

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

end

/-! ## JacobianCore -/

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

end

/-! ## Jacobian -/

noncomputable section
open Real Set
namespace Ellipsoid

theorem jacobian_identity {x : Plane} (hx : x ∈ U) :
    detPlane (fderiv ℝ phi x) = -((x.2-x.1)^3 * (x.2+x.1)^3 / 8) *
      detForm (fderiv ℝ (fderiv ℝ (energy (phi x).1 (phi x).2)) x) :=
  (jacobian_at hx (smooth_energy analysisLaws _ _ hx) (stationary_phi hx)).2

theorem jacobian_negative {x : Plane} (hx : x ∈ D) :
    DifferentiableAt ℝ phi x ∧ detPlane (fderiv ℝ phi x) < 0 := by
  have ha := hx.1.1
  have hb := ha.trans hx.1.2
  have hd := sub_pos.mpr hx.1.2
  obtain ⟨hf, he⟩ := jacobian_at hx.1 (smooth_energy analysisLaws _ _ hx.1) (stationary_phi hx.1)
  refine ⟨hf, ?_⟩
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (detForm_pos (shape_hessian hx))

end Ellipsoid

end

/-! ## MapCheck -/

/-! Direct version of the two-equation test, with no regularity assumptions. -/
noncomputable section
open Set MeasureTheory

theorem fluid_ellipsoids_parameter_map :
    let P := fun x y : ℝ => ∫ t in Ioi (0 : ℝ),
      (x^2 / (t + x^2) - ((x*y)⁻¹)^2 / (t + ((x*y)⁻¹)^2)) / x *
        (1 / Real.sqrt ((t+x^2)*(t+y^2)*(t+((x*y)⁻¹)^2)))
    let Φ : ℝ × ℝ → ℝ × ℝ := fun x =>
      ((x.2-x.1)^3 * (P x.2 x.1 - P x.1 x.2) / 2,
       (x.2+x.1)^3 * (P x.2 x.1 + P x.1 x.2) / 2)
    let T : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 ≤ q.2}
    let D := {x : ℝ × ℝ | (0 < x.1 ∧ x.1 < x.2) ∧ Φ x ∈ T}
    Set.BijOn Φ D T ∧ ∀ x ∈ D, DifferentiableAt ℝ Φ x ∧
      (fderiv ℝ Φ x (1,0)).1 * (fderiv ℝ Φ x (0,1)).2 -
        (fderiv ℝ Φ x (0,1)).1 * (fderiv ℝ Φ x (1,0)).2 < 0 := by
  exact ⟨Ellipsoid.bijection, fun _ hx => Ellipsoid.jacobian_negative hx⟩

#print axioms fluid_ellipsoids_parameter_map
#print axioms Ellipsoid.stationary_iff_phi
#print axioms Ellipsoid.shape_hessian
#print axioms Ellipsoid.partialDensity_identity

end

/-! ## HolomorphicIntegral -/

/-!
A uniform differentiation lemma on the right half of the real integration
line. The compact variable u = 1/(1+t) carries the parameter dependence.
The density of the sphere supplies the integrable weight.
-/
noncomputable section
open Real MeasureTheory Set Filter Topology Metric
namespace Ellipsoid.Germs

abbrev Axes := ℂ × ℂ
abbrev Family := Axes × ℂ → ℂ

def rangeU : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
def arg (t : ℝ) : ℂ := ((1/(1+t) : ℝ) : ℂ)

lemma arg_mem {t : ℝ} (ht : 0 < t) : arg t ∈ rangeU := by
  exact ⟨1/(1+t), ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩, rfl⟩

lemma compactU : IsCompact rangeU := isCompact_Icc.image Complex.continuous_ofReal

abbrev mpos := (volume : Measure ℝ).restrict (Ioi 0)

def weight (t : ℝ) : ℂ := (kernel 1 1 1 t : ℂ)

lemma weight_norm_integrable : Integrable (fun t => ‖weight t‖) mpos := by
  simp only [weight, Complex.norm_real]
  exact (kernel_integrable one_pos one_pos one_pos).norm

def liftWeight {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Axes × ℂ → E) (x : Axes) (t : ℝ) : E := weight t • F (x,arg t)

def integralFamily (F : Family) (x : Axes) := ∫ t, liftWeight F x t ∂mpos

private lemma weighted_meas {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Axes × ℂ → E} {x : Axes} (h : ∀ u ∈ rangeU, ContinuousAt F (x,u)) :
    AEStronglyMeasurable (liftWeight F x) mpos := by
  have hc : ContinuousOn (liftWeight F x) (Ioi (0 : ℝ)) := by
    intro t ht
    change 0 < t at ht
    have hw : ContinuousAt weight t := by
      unfold weight kernel
      fun_prop (disch := positivity)
    have hu : ContinuousAt arg t := by
      unfold arg
      fun_prop (disch := positivity)
    exact (hw.smul ((h _ (arg_mem ht)).comp (f := fun r => (x,arg r)) (continuousAt_const.prodMk hu))).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioi

private lemma weighted_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Axes × ℂ → E} {x : Axes} {C : ℝ} (h : ∀ u ∈ rangeU, ‖F (x,u)‖ ≤ C)
    {t : ℝ} (ht : 0 < t) : ‖liftWeight F x t‖ ≤ ‖weight t‖ * C := by
  rw [liftWeight, norm_smul]
  exact mul_le_mul_of_nonneg_left (h _ (arg_mem ht)) (norm_nonneg _)

private def diffX (F : Family) (z : Axes × ℂ) : Axes →L[ℂ] ℂ :=
  (fderiv ℂ F z).comp (ContinuousLinearMap.inl ℂ Axes ℂ)

private lemma hder {F : Family} {z : Axes × ℂ} (hf : ContDiffAt ℂ 1 F z) :
    HasFDerivAt (fun x => F (x,z.2)) (diffX F z) z.1 :=
  hf.differentiableAt_one.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left _ z.2)

private lemma diffX_cont {F : Family} {z : Axes × ℂ} (hf : ContDiffAt ℂ 1 F z) :
    ContinuousAt (diffX F) z :=
  (hf.continuousAt_fderiv (by norm_num)).clm_comp continuousAt_const

private lemma compact_bounds {F : Family} {x : Axes}
    (hf : ∀ u ∈ rangeU, ContDiffAt ℂ 1 F (x,u)) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ ∃ C B : ℝ, ∀ z ∈ V, ∀ u ∈ rangeU,
      ContDiffAt ℂ 1 F (z,u) ∧ ‖F (z,u)‖ ≤ C ∧ ‖diffX F (z,u)‖ ≤ B := by
  have he : ∀ᶠ z in 𝓝 x, ∀ u ∈ rangeU, ContDiffAt ℂ 1 F (z,u) :=
    compactU.eventually_forall_of_forall_eventually
      (P := fun z u => ContDiffAt ℂ 1 F (z,u)) (fun u hu => (hf _ hu).eventually (by simp))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  have hh : ∀ z ∈ closedBall x (r/2) ×ˢ rangeU, ContDiffAt ℂ 1 F z := by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    exact hball (closedBall_subset_ball (by linarith : r/2 < r) hz) u hu
  have hk := (isCompact_closedBall x (r/2)).prod compactU
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn F _ from fun z hz => (hh z hz).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (diffX F) _ from fun z hz => (diffX_cont (hh z hz)).continuousWithinAt)
  refine ⟨ball x (r/2), ball_mem_nhds _ (by positivity), isOpen_ball, C, B, ?_⟩
  intro z hz u hu
  have hzu : (z,u) ∈ closedBall x (r/2) ×ˢ rangeU := ⟨ball_subset_closedBall hz, hu⟩
  exact ⟨hh _ hzu, hC _ hzu, hB _ hzu⟩

theorem smooth_integral {F : Family} {x : Axes} (hf : ∀ u ∈ rangeU, ContDiffAt ℂ 1 F (x,u)) :
    ContDiffAt ℂ 1 (integralFamily F) x := by
  obtain ⟨V,hV,ho,C,B,h⟩ := compact_bounds hf
  have hm : ∀ z ∈ V, AEStronglyMeasurable (liftWeight F z) mpos :=
    fun z hz => weighted_meas (fun u hu => (h z hz u hu).1.continuousAt)
  have hm' : ∀ z ∈ V, AEStronglyMeasurable (liftWeight (diffX F) z) mpos :=
    fun z hz => weighted_meas (fun u hu => diffX_cont (h z hz u hu).1)
  have hb : ∀ᵐ t ∂mpos, ∀ z ∈ V, ‖liftWeight (diffX F) z t‖ ≤ ‖weight t‖ * B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun z hz => weighted_bound (fun u hu => (h z hz u hu).2.2) (mem_Ioi.mp ht)
  refine contDiffAt_one_iff.mpr ⟨fun z => ∫ t, liftWeight (diffX F) z t ∂mpos, V, hV, ?_, ?_⟩
  · apply continuousOn_of_dominated hm' (fun z hz => hb.mono (fun _ ht => ht z hz))
      (weight_norm_integrable.mul_const B)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have hd := diffX_cont (h z hz _ (arg_mem (mem_Ioi.mp ht))).1
    exact ((show ContinuousAt (fun _ : Axes => weight t) z from continuousAt_const).smul (hd.comp (f := fun v => (v,arg t))
      (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt
  · intro z hz
    have hint : Integrable (liftWeight F z) mpos := by
      apply (weight_norm_integrable.mul_const C).mono' (hm z hz)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact weighted_bound (fun u hu => (h z hz u hu).2.1) (mem_Ioi.mp ht)
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := liftWeight F) (F' := liftWeight (diffX F))
      (ho.mem_nhds hz) (eventually_of_mem (ho.mem_nhds hz) hm) hint (hm' z hz)
      hb (weight_norm_integrable.mul_const B)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w hw
    exact (hder (h w hw _ (arg_mem (mem_Ioi.mp ht))).1).const_smul (weight t)

theorem eventually_integrable {F : Family} {x : Axes}
    (hf : ∀ u ∈ rangeU, ContDiffAt ℂ 1 F (x,u)) :
    ∀ᶠ z in 𝓝 x, Integrable (liftWeight F z) mpos := by
  obtain ⟨V,hV,_,C,_,h⟩ := compact_bounds hf
  filter_upwards [hV] with z hz
  apply (weight_norm_integrable.mul_const C).mono'
    (weighted_meas (fun u hu => (h z hz u hu).1.continuousAt))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact weighted_bound (fun u hu => (h z hz u hu).2.1) (mem_Ioi.mp ht)

end Ellipsoid.Germs

end

/-! ## ComplexForce -/

/-! A holomorphic continuation of the individual gravitational terms. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Ellipsoid.Germs

attribute [local fun_prop] analyticAt_fst analyticAt_snd

def realPair (x : Plane) : Axes := (x.1,x.2)

def polar (z : Axes) := (z.1*z.2)⁻¹

def fac (x u : ℂ) := 1 - u + u*x^2

def block (w : Axes × ℂ) :=
  fac w.1.1 w.2 * fac w.1.2 w.2 * fac (polar w.1) w.2

def base : Family := fun w => 1 / ((block w) ^ ((1:ℂ)/2))

def forceFamily : Family := fun w =>
  ((w.2 * w.1.1^2 / fac w.1.1 w.2 -
    w.2 * (polar w.1)^2 / fac (polar w.1) w.2) / w.1.1) * base w

def cForce (x y : ℂ) := integralFamily forceFamily (x,y)

lemma real_polar (x y : ℝ) : polar (x,y) = (((x*y)⁻¹ : ℝ) : ℂ) := by
  simp [polar]

private lemma fac_real (x u : ℝ) :
    fac x u = ((1 - u + u*x^2 : ℝ) : ℂ) := by simp [fac]

private lemma fac_pos {x u : ℝ} (hx : 0 < x) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < 1 - u + u*x^2 := by
  rcases eq_or_lt_of_le hu.1 with h|h
  · rw [← h]
    norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2) (mul_pos h (pow_pos hx _))

lemma fac_ne {x : ℝ} {u : ℂ} (hx : 0 < x) (hu : u ∈ rangeU) : fac x u ≠ 0 := by
  obtain ⟨v,hv,rfl⟩ := hu
  rw [fac_real]
  exact Complex.ofReal_ne_zero.mpr (fac_pos hx hv).ne'

lemma block_slit {x y : ℝ} {u : ℂ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ rangeU) :
    block ((x,y),u) ∈ Complex.slitPlane := by
  obtain ⟨v,hv,rfl⟩ := hu
  simp only [block, real_polar, fac_real, ← Complex.ofReal_mul, Complex.ofReal_mem_slitPlane]
  exact mul_pos (mul_pos (fac_pos hx hv) (fac_pos hy hv)) (fac_pos (by positivity) hv)

lemma base_analytic {x y : ℝ} {u : ℂ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ rangeU) :
    AnalyticAt ℂ base ((x,y),u) := by
  have h1 : AnalyticAt ℂ block ((x,y),u) := by
    unfold block fac polar
    fun_prop (disch := simp [hx.ne',hy.ne'])
  have h2 := block_slit hx hy hu
  have h3 := h1.cpow (analyticAt_const (v := (1:ℂ)/2)) h2
  exact (analyticAt_const (v := (1:ℂ))).fun_div h3 (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero h2)))

lemma force_analytic {x y : ℝ} {u : ℂ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ rangeU) :
    AnalyticAt ℂ forceFamily ((x,y),u) := by
  have hn := fac_ne hx hu
  have hp : fac (polar (x,y)) u ≠ 0 := by
    rw [real_polar]
    exact fac_ne (by positivity) hu
  have hp' : AnalyticAt ℂ (fun w : Axes × ℂ => polar w.1) ((x,y),u) := by
    unfold polar
    fun_prop (disch := simp [hx.ne',hy.ne'])
  unfold forceFamily
  refine AnalyticAt.fun_mul (AnalyticAt.fun_div (AnalyticAt.fun_sub (AnalyticAt.fun_div ?_ ?_ hn)
    (AnalyticAt.fun_div ?_ ?_ hp)) (by fun_prop) (Complex.ofReal_ne_zero.mpr hx.ne'))
    (base_analytic hx hy hu)
  all_goals first | fun_prop | (unfold fac; fun_prop)

theorem cForce_smooth {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ContDiffAt ℂ 1 (integralFamily forceFamily) ((x:ℂ), (y:ℂ)) :=
  smooth_integral (fun _ hu => (force_analytic hx hy hu).contDiffAt)

lemma fac_arg (x t : ℝ) (ht : 0 < t) : fac x (arg t) = (((t+x^2)/(1+t) : ℝ) : ℂ) := by
  unfold arg
  rw [fac_real]
  congr 1
  field_simp
  ring

private lemma real_base {x y t : ℝ} (ht : 0 < t) :
    weight t * base ((x,y),arg t) = (density x y t : ℂ) := by
  let c := (x*y)⁻¹
  let P := (t+x^2)*(t+y^2)*(t+c^2)
  have hb : block ((x,y),arg t) = ((P/(t+1)^3 : ℝ) : ℂ) := by
    simp only [block, real_polar, fac_arg _ _ ht, ← Complex.ofReal_mul]
    congr 1
    unfold P c
    field_simp
    ring
  have hp : 0 < P := by unfold P; positivity
  have hroot : ((block ((x,y),arg t)) ^ ((1:ℂ)/2)) =
      ((Real.sqrt P / Real.sqrt ((t+1)^3) : ℝ) : ℂ) := by
    rw [hb, ← Real.sqrt_div hp.le, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  unfold base
  rw [hroot, ← Complex.ofReal_one, ← Complex.ofReal_div]
  unfold weight
  rw [← Complex.ofReal_mul]
  congr 1
  change 1 / Real.sqrt ((t+1)*(t+1)*(t+1)) *
    (1 / (Real.sqrt P / Real.sqrt ((t+1)^3))) = 1 / Real.sqrt P
  rw [show (t+1)*(t+1)*(t+1) = (t+1)^3 by ring]
  field_simp

lemma real_fraction (x t : ℝ) (ht : 0 < t) :
    arg t * (x:ℂ)^2 / fac x (arg t) = ((x^2/(t+x^2) : ℝ) : ℂ) := by
  rw [fac_arg _ _ ht]
  simp only [arg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  field_simp

theorem real_cForce (x y : ℝ) : cForce x y = (force x y : ℂ) := by
  unfold force cForce integralFamily
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  simp only [liftWeight, smul_eq_mul, forceFamily, real_polar, real_fraction _ _ ht]
  rw [mul_left_comm, real_base ht]
  simp only [partialDensity, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub]

end Ellipsoid.Germs

end

/-! ## LocalInverse -/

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
  have h := hf.hasStrictFDerivAt' he (by norm_num)
  exact ⟨hf, hf.localInverse he (by norm_num), hf.to_localInverse he (by norm_num),
    h.eventually_left_inverse, h.eventually_right_inverse⟩

theorem inverse_of_det {f : PairC → PairC} {p : PairC} (hf : ContDiffAt ℂ 1 f p)
    (hd : detC (fderiv ℂ f p) ≠ 0) : invertibleGerm f p :=
  local_inverse hf (fun _ h => zero_of_det hd h)

end Ellipsoid.Germs

end

/-! ## PhiGerms -/

/-!
Complex continuation of the explicit parameter map. At each admissible real
point the complex Jacobian equals the complexification of the real Jacobian.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

def cPhi (z : Axes) : Axes :=
  ((z.2-z.1)^3*(cForce z.2 z.1 - cForce z.1 z.2)/2,
   (z.2+z.1)^3*(cForce z.2 z.1 + cForce z.1 z.2)/2)

theorem real_cPhi (x : Plane) : cPhi (realPair x) = realPair (phi x) := by
  simp [cPhi, realPair, phi, real_cForce]

lemma smooth_cPhi {x : Plane} (ha : 0 < x.1) (hb : 0 < x.2) :
    ContDiffAt ℂ 1 cPhi (realPair x) := by
  have h₁ : ContDiffAt ℂ 1 (fun z : Axes => cForce z.1 z.2) (realPair x) :=
    cForce_smooth ha hb
  have h₂ : ContDiffAt ℂ 1 (fun z : Axes => cForce z.2 z.1) (realPair x) :=
    (cForce_smooth hb ha).comp (realPair x) (f := fun z : Axes => (z.2,z.1)) (by fun_prop)
  unfold cPhi
  fun_prop

def extendR : Plane →L[ℝ] Axes :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma real_derivative {x : Plane} (hf : DifferentiableAt ℂ cPhi (realPair x))
    (hr : DifferentiableAt ℝ phi x) (v : Plane) :
    fderiv ℂ cPhi (realPair x) (realPair v) = realPair (fderiv ℝ phi x v) := by
  have h : HasFDerivAt cPhi (fderiv ℂ cPhi (realPair x)) (extendR x) := hf.hasFDerivAt
  have hl := (h.restrictScalars ℝ).comp x extendR.hasFDerivAt
  have ht := extendR.hasFDerivAt.comp x hr.hasFDerivAt
  have he : cPhi ∘ extendR = extendR ∘ phi := funext real_cPhi
  rw [he] at hl
  exact DFunLike.congr_fun (hl.unique ht) v

theorem complex_inverse_of_real {x : Plane} (hx : x ∈ U) (hr : DifferentiableAt ℝ phi x)
    (hd : detPlane (fderiv ℝ phi x) < 0) : invertibleGerm cPhi (realPair x) := by
  have hc := smooth_cPhi hx.1 (hx.1.trans hx.2)
  have H := real_derivative hc.differentiableAt_one hr
  apply inverse_of_det hc
  have h₁ : realPair e₁ = (1,0) := by simp [realPair,e₁]
  have h₂ : realPair e₂ = (0,1) := by simp [realPair,e₂]
  rw [detC, ← h₁, ← h₂, H, H]
  simpa only [realPair, detPlane, Complex.ofReal_sub, Complex.ofReal_mul] using
    (Complex.ofReal_ne_zero.mpr hd.ne)

end Ellipsoid.Germs

end

/-! ## SphereMoment -/

/-! Exact rational coefficient of the ramified germ. -/
noncomputable section
open Set MeasureTheory Real
namespace Ellipsoid.Germs

def moment (t : ℝ) := kernel 1 1 1 t * (1/(1+t) * (1 - 1/(1+t)))

private lemma shift_integral {s : ℝ} (hs : s < -1) :
    ∫ t in Ioi (0:ℝ), (t+1)^s = -(1:ℝ)/(s+1) := by
  let f : ℝ → ℝ := fun t => t+1
  have hf : MonotoneOn f (Ioi 0) := fun _ _ _ _ h => add_le_add_left h 1
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt f 1 (Ioi 0) t :=
    fun t _ => ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt
  have him : f '' Ioi 0 = Ioi 1 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mem_Ioi.mpr (lt_add_of_pos_left 1 (mem_Ioi.mp ht))
    · intro hu
      exact ⟨u-1, mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hu)), sub_add_cancel u 1⟩
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn (f' := fun _ => 1)
    measurableSet_Ioi hd hf (fun t : ℝ => t^s)
  rw [him, integral_Ioi_rpow_of_lt hs one_pos, one_rpow] at h
  simpa only [one_smul, f] using h.symm

private lemma half_power {x : ℝ} (h : 0 < x) (n : ℕ) :
    x ^ (-(n + 1/2 : ℝ)) = 1 / (x^n * √x) := by
  rw [Real.rpow_neg h.le, Real.rpow_add h, Real.rpow_natCast, Real.sqrt_eq_rpow]
  simp only [one_div]

private lemma moment_decomposition {t : ℝ} (ht : 0 < t) :
    moment t = (t+1)^(-(2+1/2 : ℝ)) - (t+1)^(-(3+1/2 : ℝ)) := by
  have hp : 0 < t+1 := by positivity
  have h₂ := half_power hp 2
  have h₃ := half_power hp 3
  simp only [Nat.cast_ofNat] at h₂ h₃
  rw [h₂, h₃, moment, kernel, add_comm 1 t, Real.sqrt_mul (mul_pos hp hp).le,
    Real.sqrt_mul hp.le, ← sq, Real.sq_sqrt hp.le]
  field_simp

theorem moment_value : (∫ t in Ioi (0:ℝ), moment t) = 4/15 := by
  have h₂ : -(2+1/2 : ℝ) < -1 := by norm_num
  have h₃ : -(3+1/2 : ℝ) < -1 := by norm_num
  have hm : -(1:ℝ) < 0 := by norm_num
  calc
    _ = ∫ t in Ioi (0:ℝ), ((t+1)^(-(2+1/2 : ℝ)) - (t+1)^(-(3+1/2 : ℝ))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ ht => moment_decomposition (mem_Ioi.mp ht))
    _ = 4/15 := by
      rw [integral_sub (integrableOn_add_rpow_Ioi_of_lt h₂ hm)
        (integrableOn_add_rpow_Ioi_of_lt h₃ hm), shift_integral h₂, shift_integral h₃]
      norm_num

end Ellipsoid.Germs

end

/-! ## Ramification -/

/-! Removing the apparent singularity in the first parameter at the sphere. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Ellipsoid.Germs

def sphere : Axes := (1,1)

def qFamily : Family := fun w =>
  (w.2/2 * ((1-w.2-w.2*(w.1.1*w.1.2)) / (fac w.1.1 w.2 * fac w.1.2 w.2) +
    (polar w.1)^2 / (w.1.1*w.1.2*fac (polar w.1) w.2))) * base w

def jFamily : Family := fun w =>
  (w.2*(1-w.2) / (fac w.1.1 w.2 * fac (polar w.1) w.2)) * base w

def Q := integralFamily qFamily
def J := integralFamily jFamily

@[simp] lemma fac_one (u : ℂ) : fac 1 u = 1 := by unfold fac; ring

@[simp] lemma polar_sphere : polar sphere = 1 := by simp [polar,sphere]

lemma sphere_base (u : ℂ) : base (sphere,u) = 1 := by
  simp [base, block, sphere, polar]

private lemma sphere_base_smooth (u : ℂ) (hu : u ∈ rangeU) :
    ContDiffAt ℂ 1 base (sphere,u) := by
  simpa only [Complex.ofReal_one,sphere] using
    ((base_analytic (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1) hu).contDiffAt
      (n := 1))

theorem smooth_Q : ContDiffAt ℂ 1 Q sphere := by
  apply smooth_integral
  intro u hu
  have h := sphere_base_smooth u hu
  unfold qFamily
  refine ContDiffAt.mul ?_ h
  unfold fac polar
  fun_prop (disch := simp [sphere] <;> ring_nf <;> norm_num)

theorem smooth_J : ContDiffAt ℂ 1 J sphere := by
  apply smooth_integral
  intro u hu
  have h := sphere_base_smooth u hu
  unfold jFamily
  refine ContDiffAt.mul ?_ h
  unfold fac polar
  fun_prop (disch := simp [sphere] <;> ring_nf <;> norm_num)

private lemma value_at_sphere {F : Family} (hf : ∀ u, F (sphere,u) = u*(1-u)) :
    integralFamily F sphere = 4/15 := by
  have he : integralFamily F sphere = ((∫ t in Ioi (0:ℝ), moment t : ℝ) : ℂ) := by
    unfold integralFamily
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with t
    simp only [liftWeight, hf, weight, arg, moment, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [he,moment_value]
  norm_num

theorem Q_sphere : Q sphere = 4/15 := by
  apply value_at_sphere
  intro u
  simp only [qFamily, sphere_base, polar_sphere]
  simp [sphere]
  ring

theorem J_sphere : J sphere = 4/15 := by
  apply value_at_sphere
  intro u
  simp only [jFamily, sphere_base, polar_sphere]
  simp [sphere]

def safe (z : Axes) (u : ℂ) : Prop :=
  z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ fac z.1 u ≠ 0 ∧ fac z.2 u ≠ 0 ∧ fac (polar z) u ≠ 0

lemma safe_near : ∀ᶠ z in 𝓝 sphere, ∀ u ∈ rangeU, safe z u := by
  apply compactU.eventually_forall_of_forall_eventually (P := safe)
  intro u _
  have ha : ContinuousAt (fun w : Axes × ℂ => w.1.1) (sphere,u) := by fun_prop
  have hb : ContinuousAt (fun w : Axes × ℂ => w.1.2) (sphere,u) := by fun_prop
  have hx : ContinuousAt (fun w : Axes × ℂ => fac w.1.1 w.2) (sphere,u) := by
    unfold fac; fun_prop
  have hy : ContinuousAt (fun w : Axes × ℂ => fac w.1.2 w.2) (sphere,u) := by
    unfold fac; fun_prop
  have hz : ContinuousAt (fun w : Axes × ℂ => fac (polar w.1) w.2) (sphere,u) := by
    unfold fac polar
    fun_prop (disch := simp [sphere])
  filter_upwards [ha.eventually_ne (show sphere.1 ≠ 0 by simp [sphere]),
    hb.eventually_ne (show sphere.2 ≠ 0 by simp [sphere]),
    hx.eventually_ne (show fac sphere.1 u ≠ 0 by simp [sphere]),
    hy.eventually_ne (show fac sphere.2 u ≠ 0 by simp [sphere]),
    hz.eventually_ne (show fac (polar sphere) u ≠ 0 by simp)] with w h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

lemma base_swap (a b u : ℂ) : base ((b,a),u) = base ((a,b),u) := by
  simp only [base, block, polar, mul_comm b a, mul_comm (fac b u) (fac a u)]

set_option maxHeartbeats 800000 in
private lemma force_sub_algebra {a b c u : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : fac a u ≠ 0) (hb' : fac b u ≠ 0)
    (hc' : fac c u ≠ 0) :
    (u*b^2 / fac b u - u*c^2 / fac c u) / b -
      (u*a^2 / fac a u - u*c^2 / fac c u) / a =
      2*(b-a)*(u/2*((1-u-u*(a*b))/(fac a u * fac b u) + c^2/(a*b*fac c u))) := by
  field_simp
  unfold fac
  ring

lemma force_sub_identity {z : Axes} {u : ℂ} (h : safe z u) :
    forceFamily ((z.2,z.1),u) - forceFamily (z,u) = 2*(z.2-z.1)*qFamily (z,u) := by
  rcases z with ⟨a,b⟩
  rcases h with ⟨ha,hb,hx,hy,hz⟩
  simp only [forceFamily,qFamily,base_swap a b,show polar (b,a) = polar (a,b) by
    simp [polar,mul_comm]]
  rw [← sub_mul, force_sub_algebra ha hb hx hy hz]
  ring

theorem first_component :
    ∀ᶠ z in 𝓝 sphere, (cPhi z).1 = (z.2-z.1)^4 * Q z := by
  have hs : ∀ᶠ z in 𝓝 sphere, Integrable (liftWeight forceFamily z) mpos := by
    apply eventually_integrable
    intro u hu
    simpa only [Complex.ofReal_one,sphere] using
      ((force_analytic (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1) hu).contDiffAt
        (n := 1))
  have hsw : ContinuousAt (fun z : Axes => (z.2,z.1)) sphere := by fun_prop
  filter_upwards [hs,hsw.eventually hs,safe_near] with z hz hr h
  have he : cForce z.2 z.1 - cForce z.1 z.2 = 2*(z.2-z.1)*Q z := by
    unfold cForce Q integralFamily
    rw [← integral_sub hr hz, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [liftWeight,smul_eq_mul,← mul_sub,force_sub_identity (h _ (arg_mem (mem_Ioi.mp ht)))]
    ring
  simp only [cPhi,he]
  ring

private lemma diag_algebra {a c u : ℂ} (ha : a ≠ 0) (ha' : fac a u ≠ 0)
    (hc' : fac c u ≠ 0) :
    (u*a^2/fac a u-u*c^2/fac c u)/a =
      (a^2-c^2)/a * (u*(1-u)/(fac a u*fac c u)) := by
  field_simp
  unfold fac
  ring

theorem diagonal_component :
    ∀ᶠ m : ℂ in 𝓝 1, (cPhi (m,m)).2 = 8*(m^4-(m^2)⁻¹)*J (m,m) := by
  have ht : ContinuousAt (fun m : ℂ => (m,m)) 1 := by fun_prop
  filter_upwards [ht.eventually safe_near, eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with m h hm
  have he : cForce m m = (m^2-(polar (m,m))^2)/m * J (m,m) := by
    unfold cForce J integralFamily
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hpos
    rcases h _ (arg_mem (mem_Ioi.mp hpos)) with ⟨ha,_,hx,_,hz⟩
    simp only [liftWeight,smul_eq_mul,forceFamily,jFamily,diag_algebra ha hx hz]
    ring
  simp only [cPhi,he,polar]
  field_simp
  ring

end Ellipsoid.Germs

end

/-! ## SphereChart -/

/-!
The biholomorphic normal form of the parameter map at the sphere.
The fourth power and its coefficient follow from the integral identities.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

def fourthRoot (z : ℂ) := z ^ ((↑(4:ℕ) : ℂ)⁻¹)

lemma fourthRoot_pow (z : ℂ) : (fourthRoot z)^4 = z :=
  Complex.cpow_nat_inv_pow z (by norm_num : (4:ℕ) ≠ 0)

def normal (z : Axes) : Axes :=
  ((z.2-z.1) * fourthRoot (Q z), (cPhi z).2)

theorem normal_form :
    ∀ᶠ z in 𝓝 sphere, cPhi z = ((normal z).1 ^ 4, (normal z).2) := by
  filter_upwards [first_component] with z hz
  apply Prod.ext
  · simp only [normal,mul_pow,fourthRoot_pow,hz]
  · rfl

lemma phi_sphere : cPhi sphere = 0 := by
  have h := diagonal_component.self_of_nhds
  norm_num at h
  apply Prod.ext
  · simp [sphere,cPhi]
  · exact h

lemma normal_sphere : normal sphere = 0 := by
  rw [normal,phi_sphere]
  simp [sphere]

private lemma root_smooth : ContDiffAt ℂ 1 (fun z => fourthRoot (Q z)) sphere := by
  have h : Q sphere ∈ Complex.slitPlane := by
    rw [Q_sphere,Complex.mem_slitPlane_iff]
    left
    norm_num
  have ha : AnalyticAt ℂ fourthRoot (Q sphere) :=
    analyticAt_id.cpow analyticAt_const h
  exact ha.contDiffAt.comp sphere smooth_Q

lemma normal_smooth : ContDiffAt ℂ 1 normal sphere := by
  have hc : ContDiffAt ℂ 1 cPhi sphere := by
    simpa only [realPair,Complex.ofReal_one,sphere] using
      (smooth_cPhi (x := (1,1)) (by norm_num) (by norm_num))
  exact (ContDiffAt.mul (by fun_prop : ContDiffAt ℂ 1 (fun z : Axes => z.2-z.1) sphere)
    root_smooth).prodMk hc.snd

theorem diagonal_derivative :
    HasDerivAt (fun m : ℂ => (cPhi (m,m)).2) (64/5 : ℂ) 1 := by
  have hd : HasDerivAt (fun m : ℂ => 8*(m^4-(m^2)⁻¹)) 48 1 := by
    have hi := hasDerivAt_id' (1:ℂ)
    refine (((hi.pow 4).fun_sub ((hi.pow 2).inv (by simp))).const_mul 8).congr_deriv ?_
    norm_num
  have hh := (smooth_J.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq (1:ℂ)
    ((hasDerivAt_id' (1:ℂ)).prodMk (hasDerivAt_id' (1:ℂ))) rfl)
  refine (HasDerivAt.congr_of_eventuallyEq ?_ diagonal_component)
  refine (hd.fun_mul hh).congr_deriv ?_
  change 48 * J sphere + 8 * ((1:ℂ)^4 - (1^2)⁻¹) * _ = _
  rw [J_sphere]
  norm_num

private lemma deriv_fst {f : ℂ → Axes} {v : Axes} {t : ℂ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).1) v.1 t :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h

private lemma deriv_snd {f : ℂ → Axes} {v : Axes} {t : ℂ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).2) v.2 t :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h

private lemma first_differential (v : Axes) :
    (fderiv ℂ normal sphere v).1 = (v.2-v.1) * fourthRoot (Q sphere) := by
  have hp : HasDerivAt (fun t : ℂ => sphere + t • v) v 0 := by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℂ) sphere).fun_add
      ((hasDerivAt_id' (0:ℂ)).smul_const v)
  have hn := normal_smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ)
    hp (by simp)
  have hr := root_smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ)
    hp (by simp)
  have he := (deriv_fst hn).unique (((deriv_snd hp).fun_sub (deriv_fst hp)).fun_mul hr)
  simpa only [Function.comp_apply,zero_smul,add_zero,sphere,sub_self,zero_mul] using he

private lemma second_differential :
    (fderiv ℂ normal sphere (1,1)).2 = 64/5 := by
  have h := normal_smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq (1:ℂ)
    ((hasDerivAt_id' (1:ℂ)).prodMk (hasDerivAt_id' (1:ℂ))) rfl
  exact (deriv_snd h).unique diagonal_derivative

theorem normal_inverse : invertibleGerm normal sphere := by
  apply local_inverse normal_smooth
  intro v hv
  have hz := first_differential v
  rw [hv] at hz
  have hq : fourthRoot (Q sphere) ≠ 0 := by
    intro he
    have hh := fourthRoot_pow (Q sphere)
    rw [he,Q_sphere] at hh
    norm_num at hh
  have he : v.2 = v.1 := sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hq)
  have he' : v = v.1 • ((1,1) : Axes) := by ext <;> simp [he]
  have h2 := congrArg Prod.snd hv
  rw [he',map_smul,Prod.smul_snd,second_differential,smul_eq_mul] at h2
  have hx : v.1 = 0 := (mul_eq_zero.mp h2).resolve_right (by norm_num)
  exact Prod.ext hx (he.trans hx)

end Ellipsoid.Germs

end

/-! ## BranchCount -/

/-! Counting the complex germs and comparing their ordered real members. -/
noncomputable section
open Set Filter Topology Metric
namespace Ellipsoid.Germs

private lemma quad_roots (w z : ℂ) :
    z^4 = w^4 ↔ z = w ∨ z = -w ∨ z = Complex.I*w ∨ z = -(Complex.I*w) := by
  have he : z^4 - w^4 =
      (z-w)*(z- -w)*((z-Complex.I*w)*(z- -(Complex.I*w))) := by
    rw [show (z-Complex.I*w)*(z- -(Complex.I*w)) = z^2 - Complex.I^2*w^2 by ring,
      Complex.I_sq]
    ring
  rw [← sub_eq_zero,he]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

def modelFibre (q : Axes) : Set Axes := {z | z.1^4 = q.1 ∧ z.2 = q.2}

private lemma model_count (q : Axes) (hq : q.1 ≠ 0) :
    (modelFibre q).ncard = 4 := by
  let w := fourthRoot q.1
  have hw : w^4 = q.1 := fourthRoot_pow q.1
  have hn : w ≠ 0 := fun h => hq (by rw [← hw,h]; norm_num)
  have h1 : w ≠ -w := fun h => hn (by linear_combination h/2)
  have h2 : w ≠ Complex.I*w := by
    intro h
    have he := congrArg (fun a : ℂ => a^2) h
    rw [mul_pow,Complex.I_sq] at he
    exact (pow_ne_zero 2 hn) (by linear_combination he/2)
  have h3 : w ≠ -(Complex.I*w) := by
    intro h
    have he := congrArg (fun a : ℂ => a^2) h
    rw [neg_sq,mul_pow,Complex.I_sq] at he
    exact (pow_ne_zero 2 hn) (by linear_combination he/2)
  have h4 : Complex.I*w ≠ -(Complex.I*w) := by
    intro h
    exact (mul_ne_zero Complex.I_ne_zero hn) (by linear_combination h/2)
  refine ncard_eq_four.mpr ⟨(w,q.2),(-w,q.2),(Complex.I*w,q.2),(-(Complex.I*w),q.2),
    fun h => h1 (congrArg Prod.fst h), fun h => h2 (congrArg Prod.fst h),
    fun h => h3 (congrArg Prod.fst h), ?_, ?_, fun h => h4 (congrArg Prod.fst h), ?_⟩
  · intro h
    exact h3 (neg_eq_iff_eq_neg.mp (congrArg Prod.fst h))
  · intro h
    exact h2 (neg_injective (congrArg Prod.fst h))
  · ext z
    simp only [modelFibre,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,← hw,quad_roots,Prod.ext_iff]
    tauto

private lemma small_lifts {W : Set Axes} (hW : W ∈ 𝓝 (0 : Axes)) :
    ∀ᶠ q in 𝓝 (0 : Axes), modelFibre q ⊆ W := by
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hW
  filter_upwards [ball_mem_nhds (0:Axes) (by positivity : 0 < min (ε^4) ε)] with q hq
  rw [mem_ball, dist_zero_right,lt_min_iff] at hq
  intro z hz
  apply hb
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  constructor
  · apply (pow_lt_pow_iff_left₀ (norm_nonneg _) he.le (by norm_num : 4 ≠ (0:ℕ))).mp
    rw [← norm_pow,hz.1]
    exact (norm_fst_le q).trans_lt hq.1
  · rw [hz.2]
    exact (norm_snd_le q).trans_lt hq.2

/-- Four complex preimages in a fixed neighborhood of the sphere for small q₁ ≠ 0. -/
theorem four_local_branches :
    ∃ V ∈ 𝓝 sphere, ∀ᶠ q in 𝓝 (0 : Axes), q.1 ≠ 0 →
      {z ∈ V | cPhi z = q}.ncard = 4 := by
  obtain ⟨_,g,hg,hl,hr⟩ := normal_inverse
  rw [normal_sphere] at hr hg
  let V := {z | g (normal z) = z ∧ cPhi z = ((normal z).1^4,(normal z).2)}
  have hv : V ∈ 𝓝 sphere := hl.and normal_form
  have hg0 : g 0 = sphere := by rw [← normal_sphere]; exact hl.self_of_nhds
  have hv' : ∀ᶠ z in 𝓝 (0 : Axes), g z ∈ V := hg.continuousAt.eventually
    (show ∀ᶠ z in 𝓝 (g 0), z ∈ V by rw [hg0]; exact hv)
  have hn := small_lifts (W := {w | normal (g w) = w ∧ g w ∈ V}) (hr.and hv')
  refine ⟨V,hv,?_⟩
  filter_upwards [hn] with q hq
  intro he
  suffices BijOn normal {z ∈ V | cPhi z = q} (modelFibre q) from
    this.ncard_eq.trans (model_count q he)
  constructor
  · rintro z ⟨hz,h⟩
    rw [← h,hz.2]
    exact ⟨rfl,rfl⟩
  constructor
  · intro x hx y hy h
    exact hx.1.1.symm.trans ((congrArg g h).trans hy.1.1)
  · intro w hw
    obtain ⟨hw1,hw2⟩ := hq hw
    refine ⟨g w,⟨hw2,?_⟩,hw1⟩
    rw [hw2.2,hw1]
    exact Prod.ext hw.1 hw.2

lemma realPair_cont : Continuous realPair := extendR.continuous

lemma realPair_injective : Function.Injective realPair := by
  intro x y h
  exact Prod.ext (Complex.ofReal_injective (congrArg Prod.fst h))
    (Complex.ofReal_injective (congrArg Prod.snd h))

lemma normal_positive {x : Plane} (hx : x ∈ D)
    (he : (cPhi (realPair x)).1 = ((realPair x).2-(realPair x).1)^4 * Q (realPair x)) :
    ∃ r : ℝ, 0 < r ∧ (normal (realPair x)).1 = (r : ℂ) := by
  let d := x.2-x.1
  let t := (phi x).1/d^4
  have hd : 0 < d := sub_pos.mpr hx.1.2
  have ht : 0 < t := div_pos hx.2.1 (pow_pos hd 4)
  have hq : Q (realPair x) = (t : ℂ) := by
    rw [real_cPhi] at he
    have hw : ((d:ℂ)^4 * Q (realPair x)) = ((phi x).1 : ℂ) := by
      simpa only [d,realPair,Complex.ofReal_sub] using he.symm
    rw [show (t:ℂ) = ((phi x).1:ℂ)/(d:ℂ)^4 by simp [t]]
    exact (eq_div_iff (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hd.ne'))).mpr
      ((mul_comm _ _).trans hw)
  refine ⟨d*t^((4:ℝ)⁻¹),mul_pos hd (Real.rpow_pos_of_pos ht _),?_⟩
  simp only [normal,hq]
  simp only [fourthRoot,realPair,Complex.ofReal_mul,Complex.ofReal_cpow ht.le]
  norm_num [d]

/-- No second ordered real branch near the sphere, using only the normal form. -/
theorem ordered_near_sphere :
    ∃ V ∈ 𝓝 ((1,1) : Plane), InjOn phi (D ∩ V) := by
  obtain ⟨_,g,_,hl,_⟩ := normal_inverse
  have hm := (hl.and normal_form).and first_component
  let V := {x | g (normal (realPair x)) = realPair x ∧
    cPhi (realPair x) = ((normal (realPair x)).1^4,(normal (realPair x)).2) ∧
    (cPhi (realPair x)).1 = ((realPair x).2-(realPair x).1)^4*Q (realPair x)}
  have h0 : realPair (1,1) = sphere := by simp [realPair,sphere]
  have hv : V ∈ 𝓝 ((1,1) : Plane) := by
    have ht : Tendsto realPair (𝓝 ((1,1) : Plane)) (𝓝 sphere) := by
      rw [← h0]
      exact realPair_cont.continuousAt
    filter_upwards [ht.eventually hm] with x h
    exact ⟨h.1.1,h.1.2,h.2⟩
  refine ⟨V,hv,?_⟩
  rintro x ⟨hx,hvx⟩ y ⟨hy,hvy⟩ he
  obtain ⟨a,ha,ha'⟩ := normal_positive hx hvx.2.2
  obtain ⟨b,hb,hb'⟩ := normal_positive hy hvy.2.2
  have hxy : cPhi (realPair x) = cPhi (realPair y) := by rw [real_cPhi,real_cPhi,he]
  rw [hvx.2.1,hvy.2.1,ha',hb'] at hxy
  obtain ⟨h1,h2⟩ := Prod.mk.inj hxy
  have hr : a = b := (pow_left_inj₀ ha.le hb.le (by norm_num : 4 ≠ (0:ℕ))).mp
    (Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using h1))
  have ht : normal (realPair x) = normal (realPair y) :=
    Prod.ext (by rw [ha',hb',hr]) h2
  exact realPair_injective (hvx.1.symm.trans ((congrArg g ht).trans hvy.1))

end Ellipsoid.Germs

end

/-! ## ForceBound -/

/-! A closed numerical lower bound, uniform in both orderings of the axes. -/
noncomputable section
open Set Real MeasureTheory
namespace Ellipsoid

def radialDensity (x y z t : ℝ) :=
  kernel (x^2) (y^2) (z^2) t * (t / ((t+x^2)*(t+z^2)))

def radial (x y z : ℝ) := ∫ t in Ioi (0:ℝ), radialDensity x y z t

lemma radial_integrable {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IntegrableOn (radialDensity x y z) (Ioi 0) := by
  have hk := kernel_integrable (pow_pos hx 2) (pow_pos hy 2) (pow_pos hz 2)
  apply (hk.mul_const (1/x^2)).mono' (Measurable.aestronglyMeasurable (by
    unfold radialDensity kernel; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have hp : 0 < kernel (x^2) (y^2) (z^2) t := by unfold kernel; positivity
  rw [Real.norm_eq_abs, radialDensity, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith only [sq_nonneg t, mul_nonneg (sq_nonneg x) (sq_nonneg z),
    mul_nonneg ht.le (sq_nonneg z)]

lemma radial_diagonal {b : ℝ} (hb : 0 < b) : radial b b b = 4/(15*b^3) := by
  have hd := integral_comp_mul_left_Ioi' (radialDensity b b b) 0 (pow_pos hb 2)
  rw [mul_zero, smul_eq_mul] at hd
  have he : 4 / (15*b^3) = (∫ t in Ioi (0:ℝ), Germs.moment t) / b^3 := by
    rw [Germs.moment_value]
    ring
  rw [radial, ← hd, he, ← integral_const_mul, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  simp only [radialDensity,Germs.moment,kernel]
  rw [show (b^2*t+b^2)*(b^2*t+b^2)*(b^2*t+b^2) =
      (b^3)^2*((t+1)*(t+1)*(t+1)) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (pow_pos hb 3).le, add_comm 1 t]
  have h1 : 0 < √((t+1)*(t+1)*(t+1)) := by positivity
  field_simp
  ring

lemma radial_bound {x y z b : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : x ≤ b) (hy' : y ≤ b) (hz' : z ≤ b) : 4/(15*b^3) ≤ radial x y z := by
  have hb := hx.trans_le hx'
  rw [← radial_diagonal hb]
  exact setIntegral_mono_on (radial_integrable hb hb hb) (radial_integrable hx hy hz)
    measurableSet_Ioi (by
      intro t ht
      change 0 < t at ht
      unfold radialDensity kernel
      gcongr)

lemma radial_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < radial x y z := by
  apply lt_of_lt_of_le _ (radial_bound hx hy hz (show x ≤ x+y+z by linarith)
    (by linarith) (by linarith))
  positivity

lemma force_radial {x y z : ℝ} (hx : 0 < x) (hc : (x*y)⁻¹ = z) :
    force x y = (x^2-z^2)/x * radial x y z := by
  rw [force, radial, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  simp only [partialDensity_identity hx ht, density, hc, radialDensity, div_eq_mul_inv, mul_inv_rev]
  ring

lemma force_sign {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : (x*y)⁻¹ = z) :
    (0 < force x y ↔ z < x) ∧ (force x y < 0 ↔ x < z) := by
  have hz : 0 < z := by rw [← hc]; positivity
  rw [force_radial hx hc]
  constructor
  · rw [mul_pos_iff_of_pos_right (radial_pos hx hy hz), div_pos_iff_of_pos_right hx,
        sub_pos, sq_lt_sq₀ hz.le hx.le]
  · rw [← neg_pos, ← neg_mul, ← neg_div, neg_sub, mul_pos_iff_of_pos_right (radial_pos hx hy hz),
        div_pos_iff_of_pos_right hx, sub_pos, sq_lt_sq₀ hx.le hz.le]

end Ellipsoid

end

/-! ## ShapeBound -/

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

end

/-! ## Continuation -/

/-!
Continuation of the ordered count. This module imports neither the global
minimum comparison nor the theorem asserting uniqueness. Its only local
hypothesis is the sign of the Jacobian at admissible configurations.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

def regular : Prop := ∀ x ∈ D, DifferentiableAt ℝ phi x ∧ detPlane (fderiv ℝ phi x) < 0

private def back : Axes →L[ℝ] Plane :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem phi_smooth {x : Plane} (ha : 0 < x.1) (hb : 0 < x.2) :
    ContDiffAt ℝ 1 phi x := by
  have he : phi = back ∘ cPhi ∘ extendR := by
    funext y
    change phi y = back (cPhi (realPair y))
    rw [real_cPhi]
    exact Prod.ext (Complex.ofReal_re _).symm (Complex.ofReal_re _).symm
  rw [he]
  exact back.contDiff.contDiffAt.comp x
    (((smooth_cPhi ha hb).restrict_scalars ℝ).comp x extendR.contDiff.contDiffAt)

theorem phi_inverse (h : regular) {x : Plane} (hx : x ∈ D) :
    invertibleGerm cPhi (realPair x) :=
  complex_inverse_of_real hx.1 (h x hx).1 (h x hx).2

private lemma local_injection (h : regular) {x : Plane} (hx : x ∈ D) :
    ∃ V ∈ 𝓝 x, InjOn phi V := by
  obtain ⟨_,g,_,hl,_⟩ := phi_inverse h hx
  refine ⟨{z | g (cPhi (realPair z)) = realPair z}, realPair_cont.continuousAt.eventually hl, ?_⟩
  intro y hy z hz he
  have hh : cPhi (realPair y) = cPhi (realPair z) := by rw [real_cPhi,real_cPhi,he]
  exact realPair_injective (Eq.trans (Eq.symm hy) ((congrArg g hh).trans hz))

lemma maps_near (h : regular) {x : Plane} (hx : x ∈ D)
    {V : Set Plane} (hv : V ∈ 𝓝 x) : phi '' V ∈ 𝓝 (phi x) := by
  have hp := phi_smooth hx.1.1 (hx.1.1.trans hx.1.2)
  let L := fderiv ℝ phi x
  have hi : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hvv
    have hw : v.1 • L e₁ + v.2 • L e₂ = 0 := by
      rw [← map_smul,← map_smul,← map_add,← split_plane]
      exact hvv
    have ha := congrArg Prod.fst hw
    have hb := congrArg Prod.snd hw
    change v.1*(L e₁).1 + v.2*(L e₂).1 = 0 at ha
    change v.1*(L e₁).2 + v.2*(L e₂).2 = 0 at hb
    have hd : detPlane L ≠ 0 := (h x hx).2.ne
    refine Prod.ext ((mul_eq_zero.mp (show detPlane L * v.1 = 0 from ?_)).resolve_left hd)
      ((mul_eq_zero.mp (show detPlane L * v.2 = 0 from ?_)).resolve_left hd)
    · unfold detPlane
      linear_combination (L e₂).2 * ha - (L e₂).1 * hb
    · unfold detPlane
      linear_combination (L e₁).1 * hb - (L e₁).2 * ha
  have ht : LinearMap.range L.toLinearMap = ⊤ := LinearMap.ker_eq_bot_iff_range_eq_top.mp hi
  rw [← (hp.hasStrictFDerivAt (by norm_num)).map_nhds_eq_of_surj ht]
  exact image_mem_map hv

def ray (A B t : ℝ) : Plane := (t*A,t*B)

def bad (A B : ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ x y : Plane, x ∈ U ∧ y ∈ U ∧ x ≠ y ∧
    phi x = ray A B t ∧ phi y = ray A B t}

private lemma on_ray {A B t : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (ht : 0 < t)
    {x : Plane} (hx : x ∈ U) (he : phi x = ray A B t) : x ∈ D := by
  refine ⟨hx, ?_⟩
  rw [he]
  exact ⟨mul_pos ht hA, mul_nonneg ht.le hB⟩

private lemma ray_cont (A B : ℝ) : Continuous (ray A B) := by unfold ray; fun_prop

theorem bad_open (h : regular) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    IsOpen (bad A B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨ht,x,y,hx,hy,hne,hex,hey⟩
  obtain ⟨V,W,hV,hW,hd⟩ := t2_separation_nhds hne
  have hu := maps_near h (on_ray hA hB ht hx hex) (inter_mem (open_U.mem_nhds hx) hV)
  have hv := maps_near h (on_ray hA hB ht hy hey) (inter_mem (open_U.mem_nhds hy) hW)
  rw [hex] at hu
  rw [hey] at hv
  have hc : ContinuousAt (ray A B) t := (ray_cont _ _).continuousAt
  filter_upwards [lt_mem_nhds ht, hc.preimage_mem_nhds hu, hc.preimage_mem_nhds hv]
    with r hr hr1 hr2
  obtain ⟨z,⟨hz,hz'⟩,h₁⟩ := hr1
  obtain ⟨w,⟨hw,hw'⟩,h₂⟩ := hr2
  exact ⟨hr,z,w,hz,hw,fun he => Set.disjoint_left.mp hd (he ▸ hz') hw',h₁,h₂⟩

private def bound (q : Plane) := max (60*q.1) (15*q.2/2)

private lemma bound_cont : Continuous bound := by unfold bound; fun_prop

private lemma upper_estimate {x : Plane} (hx : x ∈ D) {C : ℝ} (hc : bound (phi x) ≤ C) :
    x.2 ≤ max 2 (16*C) := by
  rcases le_total x.2 2 with h|h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  have hp : 0 < x.2 := by linarith
  have h3 : (2:ℝ)^3 ≤ x.2^3 := pow_le_pow_left₀ (by norm_num) h 3
  have hh : 1/2 ≤ 1 - 1/x.2^3 := by
    have : 1/x.2^3 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hu := (escape_bound hx).2.2.trans hc
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh 4) hp.le
  linarith

private def box (M : ℝ) : Set Plane := Icc (0,1) (M,M)

private lemma box_mem {x : Plane} (hx : x ∈ D) {C : ℝ} (hc : bound (phi x) ≤ C) :
    x ∈ box (max 2 (16*C)) := by
  have hb := upper_estimate hx hc
  exact ⟨⟨hx.1.1.le,(escape_bound hx).1⟩,⟨hx.1.2.le.trans hb,hb⟩⟩

lemma limit_shape {X : ℕ → Plane} {x q : Plane} (h : ∀ n, X n ∈ D)
    (hx : Tendsto X atTop (𝓝 x)) (hq : Tendsto (phi ∘ X) atTop (𝓝 q)) :
    0 < x.1 ∧ x.1 ≤ x.2 ∧ phi x = q ∧ (q.1 = 0 → q.2 = 0 → x = (1,1)) := by
  have hb : 1 ≤ x.2 := ge_of_tendsto' hx.snd_nhds (fun n => (escape_bound (h n)).1)
  have hp : 0 < x.2 := zero_lt_one.trans_le hb
  have hh : Tendsto (fun n => 1/(X n).2^2) atTop (𝓝 (1/x.2^2)) :=
    tendsto_const_nhds.div (hx.snd_nhds.pow 2) (pow_ne_zero _ hp.ne')
  have ha := le_of_tendsto_of_tendsto' hh hx.fst_nhds (fun n => (escape_bound (h n)).2.1)
  have ha' : 0 < x.1 := lt_of_lt_of_le (by positivity) ha
  have hc := le_of_tendsto_of_tendsto' hx.fst_nhds hx.snd_nhds (fun n => (h n).1.2.le)
  have he : phi x = q := tendsto_nhds_unique ((phi_smooth ha' hp).continuousAt.tendsto.comp hx) hq
  refine ⟨ha',hc,he,?_⟩
  intro h₁ h₂
  have hlim : Tendsto (fun n => (X n).2*(1-1/(X n).2^3)^4) atTop (𝓝 (x.2*(1-1/x.2^3)^4)) :=
    hx.snd_nhds.mul ((tendsto_const_nhds.sub
      (tendsto_const_nhds.div (hx.snd_nhds.pow 3) (pow_ne_zero _ hp.ne'))).pow 4)
  have hz := le_of_tendsto_of_tendsto' hlim (bound_cont.continuousAt.tendsto.comp hq)
    (fun n => (escape_bound (h n)).2.2)
  simp only [bound,h₁,h₂,mul_zero,zero_div,max_self] at hz
  have hbx : x.2 = 1 := by
    by_contra hn
    have hb' := hb.lt_of_ne (Ne.symm hn)
    have h3 : 1 < x.2^3 := one_lt_pow₀ hb' (by norm_num)
    have h4 : 0 < 1-1/x.2^3 := sub_pos.mpr ((div_lt_one (by positivity)).mpr h3)
    exact (not_lt.mpr hz) (mul_pos hp (pow_pos h4 _))
  rw [hbx] at hc ha
  norm_num at ha
  exact Prod.ext (le_antisymm hc ha) hbx

private lemma limit_in_U {x : Plane} {A B t : ℝ} (ht : 0 < t) (hA : 0 < A)
    (ha : 0 < x.1) (hle : x.1 ≤ x.2) (he : phi x = ray A B t) : x ∈ U := by
  refine ⟨ha,hle.lt_of_ne ?_⟩
  intro heq
  have hp := congrArg Prod.fst he
  simp only [phi,ray,heq,sub_self,zero_pow (by decide : 3 ≠ (0:ℕ)),zero_mul,zero_div] at hp
  exact (mul_pos ht hA).ne hp

theorem bad_closed (h : regular) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    IsClosed (bad A B) := by
  apply IsSeqClosed.isClosed
  intro f t hf hft
  choose x y hxy using fun n => (hf n).2
  have hx : ∀ n, x n ∈ D := fun n =>
    on_ray hA hB (hf n).1 (hxy n).1 (hxy n).2.2.2.1
  have hy : ∀ n, y n ∈ D := fun n =>
    on_ray hA hB (hf n).1 (hxy n).2.1 (hxy n).2.2.2.2
  have hq := (ray_cont A B).continuousAt.tendsto.comp hft
  let C := bound (ray A B t) + 1
  have h₁ : ∀ᶠ n in atTop, bound (ray A B (f n)) ≤ C :=
    (bound_cont.continuousAt.tendsto.comp hq).eventually
      (ge_mem_nhds (show bound (ray A B t) < C by unfold C; linarith))
  let T := box (max 2 (16*C))
  have hT : IsCompact T := isCompact_Icc
  have h₂ : ∀ᶠ n in atTop, (x n,y n) ∈ T ×ˢ T := by
    filter_upwards [h₁] with n hn
    exact ⟨box_mem (hx n) (C := C) (by rw [(hxy n).2.2.2.1]; exact hn),
      box_mem (hy n) (C := C) (by rw [(hxy n).2.2.2.2]; exact hn)⟩
  obtain ⟨p,_,σ,hσ,hs⟩ := (hT.prod hT).tendsto_subseq' h₂.frequently
  have hx' : Tendsto (x ∘ σ) atTop (𝓝 p.1) := hs.fst_nhds
  have hy' : Tendsto (y ∘ σ) atTop (𝓝 p.2) := hs.snd_nhds
  have hl := hq.comp hσ.tendsto_atTop
  have lx := limit_shape (q := ray A B t) (fun n => hx (σ n)) hx'
    (hl.congr' (Eventually.of_forall (fun n => (hxy (σ n)).2.2.2.1.symm)))
  have ly := limit_shape (q := ray A B t) (fun n => hy (σ n)) hy'
    (hl.congr' (Eventually.of_forall (fun n => (hxy (σ n)).2.2.2.2.symm)))
  have disjoint : ∀ V ∈ 𝓝 p.1, V ∈ 𝓝 p.2 → InjOn phi (D ∩ V) → False := by
    intro V hv hw hin
    obtain ⟨n,hn,hn'⟩ := ((hx'.eventually (eventually_mem_set.mpr hv)).and
      (hy'.eventually (eventually_mem_set.mpr hw))).exists
    exact (hxy (σ n)).2.2.1 (hin ⟨hx _,hn⟩ ⟨hy _,hn'⟩
      ((hxy (σ n)).2.2.2.1.trans (hxy (σ n)).2.2.2.2.symm))
  have ht : 0 ≤ t := ge_of_tendsto' hft (fun n => (hf n).1.le)
  rcases ht.eq_or_lt with hzero|hpos
  · obtain ⟨V,hV,hi⟩ := ordered_near_sphere
    have hx0 := lx.2.2.2 (by simp [ray,← hzero]) (by simp [ray,← hzero])
    have hy0 := ly.2.2.2 (by simp [ray,← hzero]) (by simp [ray,← hzero])
    exact (disjoint V (by rw [hx0]; exact hV) (by rw [hy0]; exact hV) hi).elim
  have ux := limit_in_U hpos hA lx.1 lx.2.1 lx.2.2.1
  have uy := limit_in_U hpos hA ly.1 ly.2.1 ly.2.2.1
  refine ⟨hpos,p.1,p.2,ux,uy,?_,lx.2.2.1,ly.2.2.1⟩
  intro he
  obtain ⟨V,hV,hi⟩ := local_injection h (on_ray hA hB hpos ux lx.2.2.1)
  exact disjoint V hV (he ▸ hV) (hi.mono inter_subset_right)

/-- A second proof of injectivity using the ramified complex inverse and real continuation. -/
theorem continuation_injective (h : regular) : InjOn phi D := by
  intro x hx y hy he
  by_contra hne
  let A := (phi x).1
  let B := (phi x).2
  have hA : 0 < A := hx.2.1
  have hB : 0 ≤ B := hx.2.2
  have hcl : IsClopen (bad A B) := ⟨bad_closed h hA hB,bad_open h hA hB⟩
  have h₁ : phi x = ray A B 1 := by simp [ray,A,B]
  have hfull := hcl.eq_univ ⟨1,one_pos,x,y,hx.1,hy.1,hne,h₁,he.symm.trans h₁⟩
  have : (0:ℝ) ∈ bad A B := by rw [hfull]; exact mem_univ _
  exact (lt_irrefl (0:ℝ)) this.1

/-- A convergent sequence of parameters admits a subsequence of converging
real lifts, even when the limit is the branch value. -/
lemma compact_lift {X : ℕ → Plane} {q : Plane} (h : ∀ n, X n ∈ D)
    (hq : Tendsto (phi ∘ X) atTop (𝓝 q)) :
    ∃ x : Plane, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (X ∘ σ) atTop (𝓝 x) ∧
      0 < x.1 ∧ x.1 ≤ x.2 ∧ phi x = q ∧ (q.1 = 0 → q.2 = 0 → x = (1,1)) := by
  let C := bound q + 1
  have hs := (bound_cont.continuousAt.tendsto.comp hq).eventually
    (ge_mem_nhds (show bound q < C by unfold C; linarith))
  let T := box (max 2 (16*C))
  have hT : IsCompact T := isCompact_Icc
  have hm : ∀ᶠ n in atTop, X n ∈ T := hs.mono (fun n hn => box_mem (h n) hn)
  obtain ⟨x,_,σ,hσ,hx⟩ := hT.tendsto_subseq' hm.frequently
  exact ⟨x,σ,hσ,hx,limit_shape (fun n => h (σ n)) hx (hq.comp hσ.tendsto_atTop)⟩

end Ellipsoid.Germs

end

/-! ## ImageClosed -/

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
    (continuous_subtype_val.continuousAt.tendsto.comp hq).congr'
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
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds ho] with p hp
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

end

/-! ## ComplexCheck -/

/-! Apply the continuation result to the integral map, without a regularity hypothesis. -/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

theorem regular_at_solutions : regular := fun _ hx => jacobian_negative hx

theorem complex_inverse {x : Plane} (hx : x ∈ D) :
    invertibleGerm cPhi (realPair x) :=
  phi_inverse regular_at_solutions hx

/-- A complete second count. It uses the local calculation and a known shape.
It is independent of minimization and of the global segment comparison. -/
theorem real_continuation : BijOn phi D parameters :=
  count_by_continuation regular_at_solutions

end Ellipsoid.Germs

#print axioms Ellipsoid.R_dup
#print axioms Ellipsoid.joint_midpoint
#print axioms Ellipsoid.kernel_integrable
#print axioms Ellipsoid.minimum_exists
#print axioms Ellipsoid.jacobian_identity
#print axioms Ellipsoid.escape_bound
#print axioms Ellipsoid.Germs.real_cPhi
#print axioms Ellipsoid.Germs.Q_sphere
#print axioms Ellipsoid.Germs.diagonal_derivative
#print axioms Ellipsoid.Germs.normal_inverse
#print axioms Ellipsoid.Germs.normal_form
#print axioms Ellipsoid.Germs.four_local_branches
#print axioms Ellipsoid.Germs.ordered_near_sphere
#print axioms Ellipsoid.Germs.complex_inverse
#print axioms Ellipsoid.Germs.continuation_injective
#print axioms Ellipsoid.Germs.continuation_surjective
#print axioms Ellipsoid.Germs.real_continuation
#print axioms Ellipsoid.Germs.B_zero_order
#print axioms Ellipsoid.Germs.equal_axis_anchor

end

/-! ## Series -/

/-!
Along each ray the actual ordered solution admits a local holomorphic extension
at every positive value of the ray parameter. At zero use the fourth-root
parameter. The germs agree with a single real function on overlaps.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

def ordered := Function.invFunOn phi D

theorem solution {q : Plane} (hq : q ∈ parameters) :
    ordered q ∈ D ∧ phi (ordered q) = q :=
  Function.invFunOn_pos (real_continuation.2.2 hq)

private lemma selected_limit {q x : Plane}
    (hu : ∀ y : Plane, 0 < y.1 → y.1 ≤ y.2 → phi y = q →
      (q.1 = 0 → q.2 = 0 → y = (1,1)) → y = x) :
    Tendsto ordered (𝓝[parameters] q) (𝓝 x) := by
  by_contra hn
  obtain ⟨V,hV,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  have hm : ∃ᶠ r in 𝓝[parameters] q, ordered r ∉ V ∧ r ∈ parameters :=
    hf.and_eventually self_mem_nhdsWithin
  obtain ⟨u,hu',hur⟩ := exists_seq_forall_of_frequently hm
  have ht : Tendsto (phi ∘ (ordered ∘ u)) atTop (𝓝 q) :=
    (tendsto_nhdsWithin_iff.mp hu').1.congr'
      (Eventually.of_forall fun n => (solution (hur n).2).2.symm)
  obtain ⟨y,σ,_,hy,ha,hb,he,hs⟩ :=
    compact_lift (X := ordered ∘ u) (fun n => (solution (hur n).2).1) ht
  rw [hu y ha hb he hs] at hy
  obtain ⟨n,hn⟩ := (hy.eventually_mem hV).exists
  exact (hur (σ n)).1 hn

theorem approach_sphere : Tendsto ordered (𝓝[parameters] 0) (𝓝 ((1,1) : Plane)) :=
  selected_limit (fun _ _ _ _ h => h rfl rfl)

theorem ordered_continuous : ContinuousOn ordered parameters := by
  intro q hq
  apply selected_limit
  intro y ha hb he _
  have hne : y.1 ≠ y.2 := by
    intro h
    have hz : (phi y).1 = 0 := by simp [phi,h]
    rw [he] at hz
    exact hq.1.ne' hz
  have hy : y ∈ D := ⟨⟨ha,hb.lt_of_ne hne⟩,by rw [he]; exact hq⟩
  exact real_continuation.2.1 hy (solution hq).1 (he.trans (solution hq).2.symm)

def cRay (A B : ℝ) (t : ℂ) : Axes := (t*A,t*B)

lemma cRay_real (A B t : ℝ) : cRay A B t = realPair (ray A B t) := by
  simp [cRay,realPair,ray]

private lemma ray_mem {A B t : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (ht : 0 < t) :
    ray A B t ∈ parameters := ⟨mul_pos ht hA, mul_nonneg ht.le hB⟩

private lemma analytic_of_C1 {g : ℂ → Axes} {t : ℂ} (h : ContDiffAt ℂ 1 g t) :
    AnalyticAt ℂ g t := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually (by simp)] with z hz
  exact hz.differentiableAt_one

theorem regular_series {A B t : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (ht : 0 < t) :
    ∃ g : ℂ → Axes, AnalyticAt ℂ g t ∧
      (∀ᶠ z in 𝓝 (t : ℂ), cPhi (g z) = cRay A B z) ∧
      ∀ᶠ s : ℝ in 𝓝 t, g (s:ℂ) = realPair (ordered (ray A B s)) := by
  have hp := ray_mem hA hB ht
  obtain ⟨hd,he⟩ := solution hp
  obtain ⟨_,j,hj,hl,hr⟩ := complex_inverse hd
  rw [real_cPhi,he,← cRay_real] at hj hr
  have hc : ContDiffAt ℂ 1 (cRay A B) (t:ℂ) := by unfold cRay; fun_prop
  refine ⟨j ∘ cRay A B,analytic_of_C1 (hj.comp _ hc),hc.continuousAt.eventually hr,?_⟩
  have hh : Tendsto (ray A B) (𝓝 t) (𝓝[parameters] (ray A B t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (show Continuous (ray A B) by unfold ray; fun_prop).continuousAt
    · exact (lt_mem_nhds ht).mono fun _ hs => ray_mem hA hB hs
  have hu := (realPair_cont.continuousAt.tendsto.comp ((ordered_continuous _ hp).tendsto.comp hh))
  filter_upwards [hu.eventually hl,lt_mem_nhds ht] with s hs hp'
  rw [Function.comp_apply,cRay_real]
  simpa only [Function.comp_apply,real_cPhi,(solution (ray_mem hA hB hp')).2] using hs

def rootRay (A B : ℝ) (z : ℂ) : Axes := (z * fourthRoot A, z^4*B)

private lemma principal_root_real {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ fourthRoot a = (r : ℂ) := by
  refine ⟨a^((4:ℝ)⁻¹),Real.rpow_pos_of_pos ha _,?_⟩
  rw [fourthRoot,Complex.ofReal_cpow ha.le]
  norm_num

private lemma real_chart {A B t : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (ht : 0 < t)
    (h : (cPhi (realPair (ordered (ray A B (t^4))))).1 =
        ((realPair (ordered (ray A B (t^4)))).2-(realPair (ordered (ray A B (t^4)))).1)^4 *
          Q (realPair (ordered (ray A B (t^4))))) :
    normal (realPair (ordered (ray A B (t^4)))) = rootRay A B t := by
  obtain ⟨hd,he⟩ := solution (ray_mem hA hB (pow_pos ht 4))
  obtain ⟨r,hr,he'⟩ := normal_positive hd h
  obtain ⟨a,ha,hea⟩ := principal_root_real hA
  have hw : (r:ℂ)^4 = ((t:ℂ)*fourthRoot A)^4 := by
    rw [← he',normal,mul_pow,fourthRoot_pow,← h,real_cPhi,he,mul_pow,fourthRoot_pow]
    simp [ray,realPair]
  have hr' : r = t*a := by
    rw [hea,← Complex.ofReal_mul,← Complex.ofReal_pow,← Complex.ofReal_pow] at hw
    exact (pow_left_inj₀ hr.le (mul_pos ht ha).le (by norm_num : 4 ≠ (0:ℕ))).mp
      (Complex.ofReal_injective hw)
  refine Prod.ext ?_ ?_
  · rw [he',hr']
    simp [rootRay,hea]
  · change (cPhi (realPair (ordered (ray A B (t^4))))).2 = _
    rw [real_cPhi, he]
    simp [rootRay,realPair,ray]

/-- A holomorphic parametrization over z ↦ z⁴, with the positive ordered lift specified. -/
theorem ramified_series {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ g : ℂ → Axes, AnalyticAt ℂ g 0 ∧ g 0 = sphere ∧
      (∀ᶠ z in 𝓝 (0:ℂ), normal (g z) = rootRay A B z ∧ cPhi (g z) = cRay A B (z^4)) ∧
      ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), g (s:ℂ) = realPair (ordered (ray A B (s^4))) := by
  obtain ⟨_,j,hj,hl,hr⟩ := normal_inverse
  rw [normal_sphere] at hj hr
  have hj0 : j 0 = sphere := by rw [← normal_sphere]; exact hl.self_of_nhds
  have hr0 : rootRay A B 0 = 0 := by simp [rootRay]
  have hc : ContDiffAt ℂ 1 (rootRay A B) 0 := by unfold rootRay; fun_prop
  have hc' : Tendsto (rootRay A B) (𝓝 0) (𝓝 0) := by
    simpa only [hr0] using hc.continuousAt.tendsto
  have hj' : Tendsto j (𝓝 0) (𝓝 sphere) := by simpa only [hj0] using hj.continuousAt.tendsto
  have hg : ContDiffAt ℂ 1 (j ∘ rootRay A B) 0 :=
    (show ContDiffAt ℂ 1 j (rootRay A B 0) by rw [hr0]; exact hj).comp _ hc
  refine ⟨j ∘ rootRay A B,analytic_of_C1 hg,by rw [Function.comp_apply,hr0,hj0],?_,?_⟩
  · filter_upwards [hc'.eventually hr,(hj'.comp hc').eventually normal_form] with z hz he
    refine ⟨hz,?_⟩
    rw [he, Function.comp_apply, hz]
    simp only [rootRay,cRay,mul_pow,fourthRoot_pow]
  · have ht : Tendsto (fun s : ℝ => ray A B (s^4)) (𝓝[>] 0) (𝓝[parameters] 0) := by
      have he : ray A B ((0:ℝ)^4) = 0 := by simp [ray]
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hcon : Continuous (fun s : ℝ => ray A B (s^4)) := by unfold ray; fun_prop
        simpa only [he] using hcon.continuousWithinAt (s := Ioi 0) (x := (0:ℝ)) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ray_mem hA hB (pow_pos (mem_Ioi.mp hs) _)
    have hco : Tendsto realPair (𝓝 ((1,1) : Plane)) (𝓝 sphere) := by
      simpa only [show realPair (1,1) = sphere by simp [realPair,sphere]] using
        (realPair_cont.tendsto ((1,1) : Plane))
    have hlim := hco.comp (approach_sphere.comp ht)
    filter_upwards [hlim.eventually (hl.and first_component),self_mem_nhdsWithin] with s hs hm
    rw [Function.comp_apply,← real_chart hA hB (mem_Ioi.mp hm) hs.2]
    exact hs.1

end Ellipsoid.Germs

#print axioms Ellipsoid.Germs.approach_sphere
#print axioms Ellipsoid.Germs.ordered_continuous
#print axioms Ellipsoid.Germs.regular_series
#print axioms Ellipsoid.Germs.ramified_series

end

/-! ## ContactFloor -/

/-! Transport a lower quadratic bound through the fixed-level comparison. -/
noncomputable section
open Set Real Filter Topology
namespace Ellipsoid

private lemma log_floor {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hp : 0 < f 0) (he : f 0 = g 0) (hs : deriv (fun t => f t - g t) 0 = 0)
    (hw : deriv (deriv (fun t => log (g t))) 0 ≤ 0) :
    f 0 * deriv (deriv (fun t => log (f t))) 0 ≤ deriv (deriv (fun t => f t - g t)) 0 := by
  have hq := hp.trans_eq he
  rw [deriv_fun_sub (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    sub_eq_zero] at hs
  rw [second_log hg hq] at hw
  have hw' := (div_le_iff₀ (pow_pos hq 2)).mp hw
  rw [zero_mul] at hw'
  rw [second_log hf hp,second_sub hf hg,hs,he]
  field_simp
  linarith only [hw']

lemma Level.lower_at_contact {f g : Plane → ℝ} (L : Level f g) {x : Plane} (hx : x ∈ H)
    (he : f x = g x) (hs : HasFDerivAt (fun y => f y - g y) (0 : Plane →L[ℝ] ℝ) x)
    (d : Plane) :
    f x * fderiv ℝ (fderiv ℝ (fun y => log (f y))) x d d ≤
      fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x d d := by
  have ht : x + (0:ℝ) • d ∈ H := by simpa
  have hdiff : deriv (fun t : ℝ => f (x+t • d) - g (x+t • d)) 0 = 0 := by
    have h0 : DifferentiableAt ℝ (fun y => f y - g y) (x + (0:ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hs.differentiableAt
    simpa only [zero_smul, add_zero, hs.fderiv, zero_apply] using
      (h0.deriv_comp_add_smul (x := x) (y := d) (t := (0:ℝ)))
  have hw := L.weak hx d
  rw [← line_second_zero d ((L.sg _ hx).log (L.pg _ hx).ne')] at hw
  have hl := log_floor (line_smooth (d := d) (L.sf _ ht)) (line_smooth (d := d) (L.sg _ ht))
    (L.pf _ ht) (by simpa only [zero_smul,add_zero]) hdiff hw
  rw [← line_second_zero d ((L.sf _ hx).log (L.pf _ hx).ne'),
    ← line_second_zero d ((L.sf _ hx).sub (L.sg _ hx))]
  simpa only [zero_smul,add_zero] using hl

private lemma ambient_hessian (L : AnalysisLaws) {x : Plane} {A B : ℝ} (h : ℝ)
    (hx : x ∈ U) (hs : stationary A B x) (d : Plane) :
    fderiv ℝ (fderiv ℝ (fun v => upper A B h v - lower v)) (chart x)
      (fderiv ℝ chart x d) (fderiv ℝ chart x d) =
    fderiv ℝ (fderiv ℝ (energy A B)) x d d := by
  have hw := chart_mem hx
  have he : (fun v => upper A B h v - lower v) =ᶠ[𝓝 (chart x)]
      (fun v => (energy A B ∘ axes) v + h) := by
    filter_upwards [open_H.mem_nhds hw] with v hv
    exact shifted_eq hv A B h
  have hd : fderiv ℝ (fun v => upper A B h v - lower v) =ᶠ[𝓝 (chart x)]
      fderiv ℝ (energy A B ∘ axes) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with v hv
    rw [hv, fderiv_add_const]
  have hf' : ContDiffAt ℝ 2 (energy A B) (axes (chart x)) := by
    rw [axes_chart hx]
    exact smooth_energy L A B hx
  have hs' : HasFDerivAt (energy A B) (0 : Plane →L[ℝ] ℝ) (axes (chart x)) := by
    rwa [axes_chart hx]
  rw [hd.fderiv_eq, second_comp_critical hf' (axes_smooth hw) hs',left_inverse_tangent hx,
    axes_chart hx]

theorem ambient_floor (L : AnalysisLaws) {x : Plane} {A B : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hx : x ∈ U) (hs : stationary A B x)
    (hn : energy A B x < 0) (v : Plane) :
    let w := chart x
    let d := fderiv ℝ chart x v
    let k := kin A B x
    let h := -energy A B x
    kappa A w * (stretch d)^2 + h/((k+h)*k) * (rate k (coupling A w) d)^2 ≤
      fderiv ℝ (fderiv ℝ (energy A B)) x v v := by
  let h := -energy A B x
  have hh : 0 < h := neg_pos.mpr hn
  have hw := chart_mem hx
  have he : upper A B h (chart x) = lower (chart x) := by
    rw [← sub_eq_zero, shifted_eq hw, Function.comp_apply, axes_chart hx]
    exact add_neg_cancel _
  have hl := shape_level L hA hB hh
  have hp := hl.lower_at_contact hw he (critical_in_chart hx hs h) (fderiv ℝ chart x v)
  rw [ambient_hessian L h hx hs v] at hp
  have hm := (rot_floor hA hB hh hw (fderiv ℝ chart x v)).trans hp
  rw [rot_chart A B hx] at hm
  exact hm

end Ellipsoid

end

/-! ## Quadratic -/

/-!
Recover an explicit lower bound for a two-dimensional determinant
from two squared linear forms. No symmetry assumption is required.
-/
noncomputable section
open Set Real
namespace Ellipsoid

private lemma cauchy2 {c d : ℝ} (a b x y : ℝ) :
    c*d*(a*y-x*b)^2 ≤ (c*a^2+d*b^2)*(c*x^2+d*y^2) := by
  nlinarith only [sq_nonneg (c*a*x+d*b*y)]

lemma determinant_floor {M : Form} {T : Plane →L[ℝ] Plane} {c d k e : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < M e₁ e₁)
    (h : ∀ v, c*(stretch (T v))^2 + d*(rate k e (T v))^2 ≤ M v v) :
    c*d*(2*k*detPlane T)^2 ≤ detForm M := by
  let v := (-M e₂ e₁) • e₁ + (M e₁ e₁) • e₂
  have hid : M v v = M e₁ e₁ * detForm M := by
    simp only [v,detForm,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  have ht : stretch (T e₁) * rate k e (T v) - stretch (T v) * rate k e (T e₁) =
      M e₁ e₁ * (2*k*detPlane T) := by
    simp only [v,stretch,rate,detPlane,map_add,map_smul,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hh := (cauchy2 (c := c) (d := d) (stretch (T e₁)) (rate k e (T e₁))
    (stretch (T v)) (rate k e (T v))).trans
      (mul_le_mul (h e₁) (h v) (by positivity) hp.le)
  rw [ht,hid] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [hh]

theorem chart_derivative {x : Plane} (hx : x ∈ U) (d : Plane) :
    fderiv ℝ chart x d =
      ((d.1+d.2)/(x.1+x.2), (d.1*x.2+x.1*d.2)/(x.1*x.2)) := by
  have ha := hx.1
  have hb := ha.trans hx.2
  have hl : HasDerivAt (fun t : ℝ => x+t • d) d 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const d)
  have hcomp := ((chart_smooth hx).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) hl (by simp)
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  have h₁' : HasDerivAt (fun t : ℝ => (x+t • d).1) d.1 0 := h₁
  have h₂' : HasDerivAt (fun t : ℝ => (x+t • d).2) d.2 0 := h₂
  have hd := ((h₁'.fun_add h₂').log (by simp only [zero_smul,add_zero]; positivity)).prodMk
    ((h₁'.fun_mul h₂').log (by simp only [zero_smul,add_zero]; positivity))
  simpa only [zero_smul,add_zero] using hcomp.unique hd

theorem chart_determinant {x : Plane} (hx : x ∈ U) :
    detPlane (fderiv ℝ chart x) = -(x.2-x.1)/((x.1+x.2)*(x.1*x.2)) := by
  rw [detPlane,chart_derivative hx,chart_derivative hx]
  simp only [e₁,e₂,zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one]
  have ha := hx.1
  have hb := ha.trans hx.2
  field_simp
  ring

end Ellipsoid

end

/-! ## Virial -/

/-! The polar moment and the strict virial identity in the volume-one chart. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Ellipsoid

def poleDensity (x y z t : ℝ) := z / (t+z) * kernel x y z t

def poleMoment (x y z : ℝ) := ∫ t in Ioi (0 : ℝ), poleDensity x y z t

lemma poleMoment_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < poleMoment x y z := by
  have hp : ∀ t ∈ Ioi (0:ℝ), 0 < poleDensity x y z t := by
    intro t ht
    change 0 < t at ht
    unfold poleDensity kernel
    positivity
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] poleDensity x y z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).le
  have hi : IntegrableOn (poleDensity x y z) (Ioi 0) := by
    refine (kernel_integrable hx hy hz).mono' ?_ ?_
    · unfold poleDensity kernel
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (hp _ ht)]
    change 0 < t at ht
    exact mul_le_of_le_one_left (by unfold kernel; positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
  refine (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr ?_
  have hs : Ioi 0 ⊆ Function.support (poleDensity x y z) := fun t ht => (hp t ht).ne'
  rw [inter_eq_self_of_subset_right hs]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

private lemma pole_derivative {x y z r t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun s => kernel x y (s*z) t)
      (-(z / (2*(t+r*z)) * kernel x y (r*z) t)) r := by
  apply reciprocal_sqrt_deriv (f := fun s => (t+x)*(t+y)*(t+s*z))
    (r := z/(2*(t+r*z)))
  · refine ((((hasDerivAt_id' r).mul_const z).const_add t).const_mul ((t+x)*(t+y))).congr_deriv ?_
    have hh : 0 < t+r*z := by positivity
    field_simp
  · positivity

private lemma pole_partial {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    HasDerivAt (fun r : ℝ => R x y (r*z)) (-(poleMoment x y z / 2)) 1 := by
  have hs : Ioo (1/2:ℝ) 2 ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hi := kernel_integrable hx hy (show 0 < 1*z by simpa)
  have hd := kernel_integrable hx hy (show 0 < z/2 by positivity)
  have res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r t => kernel x y (r*z) t)
    (F' := fun r t => -(z / (2*(t+r*z)) * kernel x y (r*z) t))
    hs (by
      filter_upwards with r
      unfold kernel
      exact Measurable.aestronglyMeasurable (by fun_prop))
    hi (by
      unfold kernel
      exact Measurable.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro r hr
      have hp : 0 < r := lt_trans (by norm_num) hr.1
      have hh : z/2 ≤ r*z := by nlinarith [hr.1]
      change 0 < t at ht
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by unfold kernel; positivity)]
      refine (mul_le_of_le_one_left (by unfold kernel; positivity)
        (show z / (2*(t+r*z)) ≤ 1 from (div_le_one (by positivity)).mpr (by linarith))).trans ?_
      unfold kernel
      apply one_div_le_one_div_of_le (by positivity)
      gcongr)
    hd (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact fun _ hr => pole_derivative hx hy hz (lt_trans (by norm_num) hr.1) (mem_Ioi.mp ht))
  refine res.2.congr_deriv ?_
  rw [integral_neg,poleMoment,← integral_div]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [one_mul,poleDensity,div_eq_mul_inv,mul_inv_rev]
  ring

private lemma scaled_grav {x : Plane} (hx : x ∈ U) {k : ℝ} (hk : 0 < k) :
    grav (k • x) =
      R (x.1^2) (x.2^2) ((k^6)⁻¹ * ((x.1*x.2)⁻¹)^2) / k := by
  have ha := hx.1
  have hb := ha.trans hx.2
  rw [← R_scale (by positivity) (by positivity) (by positivity) hk]
  simp only [grav, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
  congr 1
  field_simp

def Jpolar (x : Plane) := poleMoment (x.1^2) (x.2^2) (((x.1*x.2)⁻¹)^2)

theorem virial {A B : ℝ} {x : Plane} (hx : x ∈ U) (hs : stationary A B x) :
    kin A B x = grav x - 3 * Jpolar x ∧ 0 < Jpolar x := by
  have ha := hx.1
  have hb := ha.trans hx.2
  have hc : 0 < ((x.1*x.2)⁻¹)^2 := by positivity
  have hd : 0 < x.2-x.1 := sub_pos.mpr hx.2
  have hf : 0 < x.2+x.1 := by positivity
  have hi := hasDerivAt_id' (1:ℝ)
  have hpath : HasDerivAt (fun k : ℝ => energy A B (k • x)) 0 1 := by
    unfold stationary at hs
    exact hs.comp_hasDerivAt_of_eq 1 (hi.smul_const x) (one_smul ℝ x).symm
  have hr := (hi.pow 6).inv (by norm_num)
  have hg : HasDerivAt (fun k : ℝ => grav (k • x)) (3*Jpolar x - grav x) 1 := by
    have hp := pole_partial (pow_pos ha 2) (pow_pos hb 2) hc
    refine HasDerivAt.congr_of_eventuallyEq ?_ (by
      filter_upwards [lt_mem_nhds one_pos] with k hk
      exact scaled_grav hx hk)
    refine ((hp.comp_of_eq (1:ℝ) hr (by norm_num)).fun_div hi one_ne_zero).congr_deriv ?_
    simp only [Function.comp_apply,one_pow,div_one,mul_one,grav,Jpolar]
    norm_num
    ring
  have hk : HasDerivAt (fun k : ℝ => kin A B (k • x)) (-2*kin A B x) 1 := by
    have he : (fun k : ℝ => kin A B (k • x)) =ᶠ[𝓝 1] fun k => kin A B x / k^2 := by
      filter_upwards [lt_mem_nhds one_pos] with k hk
      simp only [kin,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_sub,← mul_add]
      field_simp
    refine (((hasDerivAt_const (1:ℝ) (kin A B x)).fun_div
      (hi.pow 2) (by norm_num)).congr_of_eventuallyEq he).congr_deriv ?_
    norm_num
    ring
  have h := hpath.unique (hk.fun_sub (hg.const_mul 2))
  exact ⟨by linarith, poleMoment_pos (pow_pos ha 2) (pow_pos hb 2) hc⟩

end Ellipsoid

#print axioms Ellipsoid.virial

end

/-! ## Quantitative -/

/-! Quantitative strict bounds for the two determinants. -/
noncomputable section
open Set Real
namespace Ellipsoid

private lemma kappa_chart {A : ℝ} {x : Plane} (hx : x ∈ U) :
    kappa A (chart x) = A/(x.2-x.1)^2 * ((x.1+x.2)^2*(4*(x.1*x.2))/((x.2-x.1)^2)^2) := by
  have he : (x.1+x.2)^2 - 4*(x.1*x.2) = (x.2-x.1)^2 := by ring
  simp only [kappa,(chart_exp hx).1,(chart_exp hx).2,he]

private lemma strict_scalar {A k h d s p : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hh : k < h) (hd : 0 < d) (hs : 0 < s) (hp : 0 < p) :
    8*A*k/(p*d^4) <
    A/d^2 * (s^2*(4*p)/(d^2)^2) * (h/((k+h)*k)) * (2*k*(-d/(s*p)))^2 := by
  have hpos := hk.trans hh
  calc
    _ = 8*A*k/(p*d^4) * 1 := (mul_one _).symm
    _ < 8*A*k/(p*d^4) * (2*h/(k+h)) := by
      exact mul_lt_mul_of_pos_left ((one_lt_div (by positivity)).mpr (by linarith)) (by positivity)
    _ = _ := by field_simp; ring

theorem quantitative_hessian {x : Plane} {A B : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hx : x ∈ U) (hs : stationary A B x) :
    8*A*kin A B x/((x.1*x.2)*(x.2-x.1)^4) <
      detForm (fderiv ℝ (fderiv ℝ (energy A B)) x) := by
  have ha := hx.1
  have hb := ha.trans hx.2
  have hd := sub_pos.mpr hx.2
  have hw := chart_mem hx
  have hk : 0 < kin A B x := by rw [← rot_chart A B hx]; exact rot_pos hA hB hw
  have hh : kin A B x < -energy A B x := by
    obtain ⟨hv,hp⟩ := virial hx hs
    unfold energy
    linarith
  have hn := hk.trans hh
  have he := ambient_floor analysisLaws hA hB hx hs (neg_pos.mp hn)
  have hc : 0 < kappa A (chart x) := by rw [kappa_chart hx]; positivity
  have eh : positiveHessian (energy A B) x :=
    (strict_minimum analysisLaws hA hB hx hs (neg_pos.mp hn)).1
  have hf := determinant_floor (M := fderiv ℝ (fderiv ℝ (energy A B)) x)
    (T := fderiv ℝ chart x) (k := kin A B x) (e := coupling A (chart x))
    (d := -energy A B x / ((kin A B x + -energy A B x)*kin A B x))
    hc (by positivity) (eh e₁ (by simp [e₁])) he
  rw [chart_determinant hx, kappa_chart hx] at hf
  exact (strict_scalar hA hk hh hd (add_pos ha hb) (mul_pos ha hb)).trans_le hf

theorem quantitative_jacobian {x : Plane} (hx : x ∈ D) :
    (phi x).1 * kin (phi x).1 (phi x).2 x * (x.2+x.1)^3 / ((x.1*x.2)*(x.2-x.1)) <
      -detPlane (fderiv ℝ phi x) := by
  have ha := hx.1.1
  have hb := ha.trans hx.1.2
  have hd := sub_pos.mpr hx.1.2
  have hs := add_pos hb ha
  have hh := quantitative_hessian hx.2.1 hx.2.2 hx.1 (stationary_phi hx.1)
  rw [jacobian_identity hx.1,neg_mul,neg_neg]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hh (by positivity))
  field_simp

end Ellipsoid

#print axioms Ellipsoid.quantitative_hessian
#print axioms Ellipsoid.quantitative_jacobian

end
