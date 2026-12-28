module

public import Ellipsoids.IntegralBounds

@[expose] public section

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
