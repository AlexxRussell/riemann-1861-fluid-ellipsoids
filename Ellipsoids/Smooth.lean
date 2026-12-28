module

public import Ellipsoids.Shapes

@[expose] public section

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
