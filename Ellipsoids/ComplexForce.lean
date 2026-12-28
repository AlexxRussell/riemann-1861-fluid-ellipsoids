module

public import Ellipsoids.HolomorphicIntegral
public import Ellipsoids.Force

@[expose] public section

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
