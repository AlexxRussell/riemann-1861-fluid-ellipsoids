module

public import Ellipsoids.SphereChart

@[expose] public section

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
