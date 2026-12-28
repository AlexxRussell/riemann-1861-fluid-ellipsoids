module

public import Ellipsoids.LineCalculus
public import Ellipsoids.Coordinates

@[expose] public section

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
