module

public import Ellipsoids.Series

@[expose] public section

/-!
Gluing the ordered germs. One holomorphic solution on an open connected
neighborhood of the whole nonnegative fourth-root ray includes its origin.
-/
noncomputable section
open Set Filter Topology Metric
namespace Ellipsoid.Germs

private abbrev Half := ↥(Ici (0:ℝ))

private lemma rooted_germ {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (t : Half) :
    ∃ g : ℂ → Axes, AnalyticAt ℂ g t.val ∧
      (∀ᶠ z in 𝓝 (t.val:ℂ), cPhi (g z) = cRay A B (z^4)) ∧
      (∀ᶠ s : ℝ in 𝓝 t.val, 0 < s → g s = realPair (ordered (ray A B (s^4)))) ∧
      (t.val = 0 → g 0 = sphere ∧ ∀ᶠ z in 𝓝 (0:ℂ), normal (g z) = rootRay A B z) := by
  rcases (mem_Ici.mp t.property).eq_or_lt with h|h
  · obtain ⟨g,ha,hg,he,hr⟩ := ramified_series hA hB
    rw [← h,Complex.ofReal_zero]
    exact ⟨g,ha,he.mono (fun _ hz => hz.2),eventually_nhdsWithin_iff.mp hr,
      fun _ => ⟨hg,he.mono (fun _ hz => hz.1)⟩⟩
  · obtain ⟨g,ha,he,hr⟩ := regular_series hA hB (pow_pos h 4)
    rw [Complex.ofReal_pow] at ha he
    have hp : AnalyticAt ℂ (fun z : ℂ => z^4) (t.val:ℂ) := analyticAt_id.pow 4
    have ht : Tendsto (fun s : ℝ => s^4) (𝓝 t.val) (𝓝 (t.val^4)) :=
      (show Continuous (fun s : ℝ => s^4) by fun_prop).continuousAt.tendsto
    refine ⟨g ∘ (fun z => z^4),ha.comp (f := fun z : ℂ => z^4) hp,
      hp.continuousAt.eventually he,?_,
      fun hz => False.elim (h.ne' hz)⟩
    filter_upwards [ht.eventually hr] with s hs
    intro _
    simpa only [Function.comp_apply,Complex.ofReal_pow] using hs

/-- The continued integrals are on the chosen branch, with all factors regular. -/
def branchDomain (p : Axes) : Prop :=
  p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (∀ u ∈ rangeU, block (p,u) ∈ Complex.slitPlane) ∧
  ContDiffAt ℂ 1 cPhi p

private lemma branch_near {x : Plane} (ha : 0 < x.1) (hb : 0 < x.2) :
    ∀ᶠ p in 𝓝 (realPair x), branchDomain p := by
  have h : ∀ᶠ p in 𝓝 (realPair x), ∀ u ∈ rangeU, block (p,u) ∈ Complex.slitPlane := by
    apply compactU.eventually_forall_of_forall_eventually
      (P := fun p u => block (p,u) ∈ Complex.slitPlane)
    intro u hu
    have hc : ContinuousAt block (realPair x,u) := by
      unfold block fac polar
      fun_prop (disch := simp [realPair,ha.ne',hb.ne'])
    exact hc.eventually (Complex.isOpen_slitPlane.eventually_mem (block_slit ha hb hu))
  have ha' : (realPair x).1 ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb' : (realPair x).2 ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  filter_upwards [continuous_fst.continuousAt.eventually_ne ha',
    continuous_snd.continuousAt.eventually_ne hb',h,
    (smooth_cPhi ha hb).eventually (by simp)] with p h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

private lemma rooted_disc {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (t : Half) :
    ∃ (g : ℂ → Axes) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ g (ball (t.val:ℂ) r) ∧
      (∀ z ∈ ball (t.val:ℂ) r, cPhi (g z) = cRay A B (z^4) ∧ branchDomain (g z)) ∧
      (∀ s : ℝ, 0 < s → (s:ℂ) ∈ ball (t.val:ℂ) r →
        g s = realPair (ordered (ray A B (s^4)))) ∧
      (t.val = 0 → g 0 = sphere ∧ ∀ᶠ z in 𝓝 (0:ℂ), normal (g z) = rootRay A B z) := by
  obtain ⟨g,ha,he,hr,h0⟩ := rooted_germ hA hB t
  have hb : ∀ᶠ p in 𝓝 (g (t.val:ℂ)), branchDomain p := by
    rcases (mem_Ici.mp t.property).eq_or_lt with h|h
    · rw [← h,Complex.ofReal_zero,(h0 h.symm).1]
      have e : sphere = realPair (1,1) := by simp [sphere,realPair]
      rw [e]
      exact branch_near one_pos one_pos
    · rw [hr.self_of_nhds h]
      have hm : ray A B (t.val^4) ∈ parameters :=
        ⟨mul_pos (pow_pos h 4) hA,mul_nonneg (by positivity) hB⟩
      have hu := (solution hm).1.1
      exact branch_near hu.1 (hu.1.trans hu.2)
  obtain ⟨a,pa,h⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (he.and (ha.continuousAt.eventually hb)))
  obtain ⟨b,pb,k⟩ := Metric.eventually_nhds_iff.mp hr
  refine ⟨g,min a b,lt_min pa pb,fun _ hz => (h (lt_min_iff.mp (mem_ball.mp hz)).1).1,
    fun _ hz => (h (lt_min_iff.mp (mem_ball.mp hz)).1).2,?_,h0⟩
  intro s hs hz
  refine k ?_ hs
  have hh := (lt_min_iff.mp (mem_ball.mp hz)).2
  simpa only [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real] using hh

private lemma positive_overlap {t u : Half} {r s : ℝ} {z : ℂ}
    (hz : z ∈ ball (t.val:ℂ) r ∩ ball (u.val:ℂ) s) :
    ∃ v : ℝ, 0 < v ∧ (v:ℂ) ∈ ball (t.val:ℂ) r ∩ ball (u.val:ℂ) s := by
  let x := max z.re 0
  have hx : 0 ≤ x := le_max_right _ _
  have bound (w : Half) : dist (x:ℂ) (w.val:ℂ) ≤ dist z (w.val:ℂ) := by
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,dist_eq_norm]
    have h := Complex.abs_re_le_norm (z - (w.val:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    refine le_trans ?_ h
    rcases le_total 0 z.re with h'|h'
    · rw [show x = z.re from max_eq_left h']
    · have hw : 0 ≤ w.val := w.property
      rw [show x = 0 from max_eq_right h', abs_of_nonpos (by linarith : 0-w.val ≤ 0),
        abs_of_nonpos (by linarith : z.re-w.val ≤ 0)]
      linarith
  have h : (x:ℂ) ∈ ball (t.val:ℂ) r ∩ ball (u.val:ℂ) s :=
    ⟨mem_ball.mpr ((bound t).trans_lt (mem_ball.mp hz.1)),
     mem_ball.mpr ((bound u).trans_lt (mem_ball.mp hz.2))⟩
  have he := Complex.continuous_ofReal.continuousAt.eventually
    ((isOpen_ball.inter isOpen_ball).mem_nhds h)
  obtain ⟨v,hv,hv'⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi x))).and
    self_mem_nhdsWithin).exists
  exact ⟨v,hx.trans_lt (mem_Ioi.mp hv'),hv⟩

private lemma agree_near {A B t : ℝ} (ht : 0 < t) (ha : 0 < A) (hb : 0 ≤ B)
    {g f : ℂ → Axes} (hg : AnalyticAt ℂ g t) (hf : AnalyticAt ℂ f t)
    (eg : g t = realPair (ordered (ray A B (t^4))))
    (ef : f t = realPair (ordered (ray A B (t^4))))
    (h : ∀ᶠ z in 𝓝 (t:ℂ), cPhi (g z) = cPhi (f z)) : g =ᶠ[𝓝 (t:ℂ)] f := by
  have hm : ray A B (t^4) ∈ parameters :=
    ⟨mul_pos (pow_pos ht 4) ha,mul_nonneg (by positivity) hb⟩
  obtain ⟨_,j,_,hl,_⟩ := complex_inverse (solution hm).1
  have tg := hg.continuousAt.tendsto
  have tf := hf.continuousAt.tendsto
  rw [eg] at tg
  rw [ef] at tf
  filter_upwards [tg.eventually hl,tf.eventually hl,h] with z e₁ e₂ e
  exact e₁.symm.trans ((congrArg j e).trans e₂)

/-- The parameter is z⁴. This single holomorphic lift runs from the spherical germ
to the physical branch at every positive real parameter, including when B = 0. -/
theorem holomorphic_ray {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ (V : Set ℂ) (L : ℂ → Axes),
      IsOpen V ∧ IsConnected V ∧ (∀ t : ℝ, 0 ≤ t → (t:ℂ) ∈ V) ∧
      AnalyticOnNhd ℂ L V ∧
      (∀ z ∈ V, cPhi (L z) = cRay A B (z^4) ∧ branchDomain (L z)) ∧
      L 0 = sphere ∧ (∀ᶠ z in 𝓝 (0:ℂ), normal (L z) = rootRay A B z) ∧
      ∀ t : ℝ, 0 < t → L t = realPair (ordered (ray A B (t^4))) := by
  classical
  choose g r hr ha he hf h0 using rooted_disc hA hB
  let D (i : Half) := ball (i.val:ℂ) (r i)
  have ho (i : Half) : IsOpen (D i) := isOpen_ball
  have center (i : Half) : (i.val:ℂ) ∈ D i := mem_ball_self (hr i)
  have compat (i j : Half) (z : ℂ) (hi : z ∈ D i) (hj : z ∈ D j) : g i z = g j z := by
    obtain ⟨v,hv,hx⟩ := positive_overlap (t := i) (u := j) ⟨hi,hj⟩
    have hai := (ha i).mono (inter_subset_left (t := D j))
    have haj := (ha j).mono (inter_subset_right (s := D i))
    have hc : Convex ℝ (D i ∩ D j) := (convex_ball _ _).inter (convex_ball _ _)
    refine hai.eqOn_of_preconnected_of_eventuallyEq haj hc.isPreconnected hx ?_ ⟨hi,hj⟩
    apply agree_near hv hA hB (ha i _ hx.1) (ha j _ hx.2) (hf i v hv hx.1) (hf j v hv hx.2)
    filter_upwards [((ho i).inter (ho j)).mem_nhds hx] with w hw
    exact (he i w hw.1).1.trans (he j w hw.2).1.symm
  let U := ⋃ i, D i
  let L := fun z : ℂ => if h : z ∈ U then g (mem_iUnion.mp h).choose z else sphere
  have eq (i : Half) (z : ℂ) (hi : z ∈ D i) : L z = g i z := by
    have h : z ∈ U := mem_iUnion.mpr ⟨i,hi⟩
    dsimp only [L]
    rw [dite_eq_left h]
    exact compat _ i z (mem_iUnion.mp h).choose_spec hi
  have near (i : Half) {z : ℂ} (hi : z ∈ D i) : g i =ᶠ[𝓝 z] L := by
    filter_upwards [(ho i).mem_nhds hi] with y hy
    exact (eq i y hy).symm
  have subset : Complex.ofReal '' Ici (0:ℝ) ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,center ⟨t,ht⟩⟩
  have op : IsOpen U := isOpen_iUnion ho
  have pre : IsPreconnected (Complex.ofReal '' Ici (0:ℝ)) :=
    isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn
  have zero : (0:ℂ) ∈ Complex.ofReal '' Ici (0:ℝ) :=
    ⟨0,mem_Ici.mpr le_rfl,Complex.ofReal_zero⟩
  have ins := pre.subset_connectedComponentIn zero subset
  let i₀ : Half := ⟨0,mem_Ici.mpr le_rfl⟩
  have hz : (0:ℂ) ∈ D i₀ := by simpa only [i₀,Complex.ofReal_zero] using center i₀
  refine ⟨connectedComponentIn U 0,L,op.connectedComponentIn,
    ⟨⟨0,ins zero⟩,isPreconnected_connectedComponentIn⟩,
    fun t ht => ins ⟨t,ht,rfl⟩,?_,?_,(eq i₀ 0 hz).trans (h0 i₀ rfl).1,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (connectedComponentIn_subset U 0 hz)
    exact (ha i _ hi).congr (near i hi)
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (connectedComponentIn_subset U 0 hz)
    rw [eq i z hi]
    exact he i z hi
  · filter_upwards [near i₀ hz,(h0 i₀ rfl).2] with z h₁ h₂
    exact (congrArg normal h₁.symm).trans h₂
  · intro t ht
    let i : Half := ⟨t,ht.le⟩
    exact (eq i _ (center i)).trans (hf i t ht (center i))

end Ellipsoid.Germs

#print axioms Ellipsoid.Germs.holomorphic_ray
