module

public import Ellipsoids.Shapes

@[expose] public section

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
