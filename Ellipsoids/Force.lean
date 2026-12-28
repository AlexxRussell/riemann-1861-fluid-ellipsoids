module

public import Ellipsoids.IntegralBounds

@[expose] public section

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
