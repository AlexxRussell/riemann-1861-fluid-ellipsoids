module

public import Ellipsoids.ComplexCheck

@[expose] public section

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
