module

public import Ellipsoids.Shapes

@[expose] public section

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
