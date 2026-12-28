module

public import Ellipsoids.BranchCount
public import Ellipsoids.ShapeBound

@[expose] public section

/-!
Continuation of the ordered count. This module imports neither the global
minimum comparison nor the theorem asserting uniqueness. Its only local
hypothesis is the sign of the Jacobian at admissible configurations.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

def regular : Prop := ∀ x ∈ D, DifferentiableAt ℝ phi x ∧ detPlane (fderiv ℝ phi x) < 0

private def back : Axes →L[ℝ] Plane :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem phi_smooth {x : Plane} (ha : 0 < x.1) (hb : 0 < x.2) :
    ContDiffAt ℝ 1 phi x := by
  have he : phi = back ∘ cPhi ∘ extendR := by
    funext y
    change phi y = back (cPhi (realPair y))
    rw [real_cPhi]
    exact Prod.ext (Complex.ofReal_re _).symm (Complex.ofReal_re _).symm
  rw [he]
  exact back.contDiff.contDiffAt.comp x
    (((smooth_cPhi ha hb).restrict_scalars ℝ).comp x extendR.contDiff.contDiffAt)

theorem phi_inverse (h : regular) {x : Plane} (hx : x ∈ D) :
    invertibleGerm cPhi (realPair x) :=
  complex_inverse_of_real hx.1 (h x hx).1 (h x hx).2

private lemma local_injection (h : regular) {x : Plane} (hx : x ∈ D) :
    ∃ V ∈ 𝓝 x, InjOn phi V := by
  obtain ⟨_,g,_,hl,_⟩ := phi_inverse h hx
  refine ⟨{z | g (cPhi (realPair z)) = realPair z}, realPair_cont.continuousAt.eventually hl, ?_⟩
  intro y hy z hz he
  have hh : cPhi (realPair y) = cPhi (realPair z) := by rw [real_cPhi,real_cPhi,he]
  exact realPair_injective (Eq.trans (Eq.symm hy) ((congrArg g hh).trans hz))

lemma maps_near (h : regular) {x : Plane} (hx : x ∈ D)
    {V : Set Plane} (hv : V ∈ 𝓝 x) : phi '' V ∈ 𝓝 (phi x) := by
  have hp := phi_smooth hx.1.1 (hx.1.1.trans hx.1.2)
  let L := fderiv ℝ phi x
  have hi : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hvv
    have hw : v.1 • L e₁ + v.2 • L e₂ = 0 := by
      rw [← map_smul,← map_smul,← map_add,← split_plane]
      exact hvv
    have ha := congrArg Prod.fst hw
    have hb := congrArg Prod.snd hw
    change v.1*(L e₁).1 + v.2*(L e₂).1 = 0 at ha
    change v.1*(L e₁).2 + v.2*(L e₂).2 = 0 at hb
    have hd : detPlane L ≠ 0 := (h x hx).2.ne
    refine Prod.ext ((mul_eq_zero.mp (show detPlane L * v.1 = 0 from ?_)).resolve_left hd)
      ((mul_eq_zero.mp (show detPlane L * v.2 = 0 from ?_)).resolve_left hd)
    · unfold detPlane
      linear_combination (L e₂).2 * ha - (L e₂).1 * hb
    · unfold detPlane
      linear_combination (L e₁).1 * hb - (L e₁).2 * ha
  have ht : LinearMap.range L.toLinearMap = ⊤ := LinearMap.ker_eq_bot_iff_range_eq_top.mp hi
  rw [← (hp.hasStrictFDerivAt_fderiv one_ne_zero).map_nhds_eq_of_surj ht]
  exact image_mem_map hv

def ray (A B t : ℝ) : Plane := (t*A,t*B)

def bad (A B : ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ x y : Plane, x ∈ U ∧ y ∈ U ∧ x ≠ y ∧
    phi x = ray A B t ∧ phi y = ray A B t}

private lemma on_ray {A B t : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (ht : 0 < t)
    {x : Plane} (hx : x ∈ U) (he : phi x = ray A B t) : x ∈ D := by
  refine ⟨hx, ?_⟩
  rw [he]
  exact ⟨mul_pos ht hA, mul_nonneg ht.le hB⟩

private lemma ray_cont (A B : ℝ) : Continuous (ray A B) := by unfold ray; fun_prop

theorem bad_open (h : regular) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    IsOpen (bad A B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨ht,x,y,hx,hy,hne,hex,hey⟩
  obtain ⟨V,W,hV,hW,hd⟩ := t2_separation_nhds hne
  have hu := maps_near h (on_ray hA hB ht hx hex) (inter_mem (open_U.mem_nhds hx) hV)
  have hv := maps_near h (on_ray hA hB ht hy hey) (inter_mem (open_U.mem_nhds hy) hW)
  rw [hex] at hu
  rw [hey] at hv
  have hc : ContinuousAt (ray A B) t := (ray_cont _ _).continuousAt
  filter_upwards [lt_mem_nhds ht, hc.preimage_mem_nhds hu, hc.preimage_mem_nhds hv]
    with r hr hr1 hr2
  obtain ⟨z,⟨hz,hz'⟩,h₁⟩ := hr1
  obtain ⟨w,⟨hw,hw'⟩,h₂⟩ := hr2
  exact ⟨hr,z,w,hz,hw,fun he => Set.disjoint_left.mp hd (he ▸ hz') hw',h₁,h₂⟩

private def bound (q : Plane) := max (60*q.1) (15*q.2/2)

private lemma bound_cont : Continuous bound := by unfold bound; fun_prop

private lemma upper_estimate {x : Plane} (hx : x ∈ D) {C : ℝ} (hc : bound (phi x) ≤ C) :
    x.2 ≤ max 2 (16*C) := by
  rcases le_total x.2 2 with h|h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  have hp : 0 < x.2 := by linarith
  have h3 : (2:ℝ)^3 ≤ x.2^3 := pow_le_pow_left₀ (by norm_num) h 3
  have hh : 1/2 ≤ 1 - 1/x.2^3 := by
    have : 1/x.2^3 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hu := (escape_bound hx).2.2.trans hc
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh 4) hp.le
  linarith

private def box (M : ℝ) : Set Plane := Icc (0,1) (M,M)

private lemma box_mem {x : Plane} (hx : x ∈ D) {C : ℝ} (hc : bound (phi x) ≤ C) :
    x ∈ box (max 2 (16*C)) := by
  have hb := upper_estimate hx hc
  exact ⟨⟨hx.1.1.le,(escape_bound hx).1⟩,⟨hx.1.2.le.trans hb,hb⟩⟩

lemma limit_shape {X : ℕ → Plane} {x q : Plane} (h : ∀ n, X n ∈ D)
    (hx : Tendsto X atTop (𝓝 x)) (hq : Tendsto (phi ∘ X) atTop (𝓝 q)) :
    0 < x.1 ∧ x.1 ≤ x.2 ∧ phi x = q ∧ (q.1 = 0 → q.2 = 0 → x = (1,1)) := by
  have hb : 1 ≤ x.2 := ge_of_tendsto' hx.snd_nhds (fun n => (escape_bound (h n)).1)
  have hp : 0 < x.2 := zero_lt_one.trans_le hb
  have hh : Tendsto (fun n => 1/(X n).2^2) atTop (𝓝 (1/x.2^2)) :=
    tendsto_const_nhds.div (hx.snd_nhds.pow 2) (pow_ne_zero _ hp.ne')
  have ha := le_of_tendsto_of_tendsto' hh hx.fst_nhds (fun n => (escape_bound (h n)).2.1)
  have ha' : 0 < x.1 := lt_of_lt_of_le (by positivity) ha
  have hc := le_of_tendsto_of_tendsto' hx.fst_nhds hx.snd_nhds (fun n => (h n).1.2.le)
  have he : phi x = q := tendsto_nhds_unique ((phi_smooth ha' hp).continuousAt.tendsto.comp hx) hq
  refine ⟨ha',hc,he,?_⟩
  intro h₁ h₂
  have hlim : Tendsto (fun n => (X n).2*(1-1/(X n).2^3)^4) atTop (𝓝 (x.2*(1-1/x.2^3)^4)) :=
    hx.snd_nhds.mul ((tendsto_const_nhds.sub
      (tendsto_const_nhds.div (hx.snd_nhds.pow 3) (pow_ne_zero _ hp.ne'))).pow 4)
  have hz := le_of_tendsto_of_tendsto' hlim (bound_cont.continuousAt.tendsto.comp hq)
    (fun n => (escape_bound (h n)).2.2)
  simp only [bound,h₁,h₂,mul_zero,zero_div,max_self] at hz
  have hbx : x.2 = 1 := by
    by_contra hn
    have hb' := hb.lt_of_ne (Ne.symm hn)
    have h3 : 1 < x.2^3 := one_lt_pow₀ hb' (by norm_num)
    have h4 : 0 < 1-1/x.2^3 := sub_pos.mpr ((div_lt_one (by positivity)).mpr h3)
    exact (not_lt.mpr hz) (mul_pos hp (pow_pos h4 _))
  rw [hbx] at hc ha
  norm_num at ha
  exact Prod.ext (le_antisymm hc ha) hbx

private lemma limit_in_U {x : Plane} {A B t : ℝ} (ht : 0 < t) (hA : 0 < A)
    (ha : 0 < x.1) (hle : x.1 ≤ x.2) (he : phi x = ray A B t) : x ∈ U := by
  refine ⟨ha,hle.lt_of_ne ?_⟩
  intro heq
  have hp := congrArg Prod.fst he
  simp only [phi,ray,heq,sub_self,zero_pow (by decide : 3 ≠ (0:ℕ)),zero_mul,zero_div] at hp
  exact (mul_pos ht hA).ne hp

theorem bad_closed (h : regular) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    IsClosed (bad A B) := by
  apply IsSeqClosed.isClosed
  intro f t hf hft
  choose x y hxy using fun n => (hf n).2
  have hx : ∀ n, x n ∈ D := fun n =>
    on_ray hA hB (hf n).1 (hxy n).1 (hxy n).2.2.2.1
  have hy : ∀ n, y n ∈ D := fun n =>
    on_ray hA hB (hf n).1 (hxy n).2.1 (hxy n).2.2.2.2
  have hq := (ray_cont A B).continuousAt.tendsto.comp hft
  let C := bound (ray A B t) + 1
  have h₁ : ∀ᶠ n in atTop, bound (ray A B (f n)) ≤ C :=
    (bound_cont.continuousAt.tendsto.comp hq).eventually
      (ge_mem_nhds (show bound (ray A B t) < C by unfold C; linarith))
  let T := box (max 2 (16*C))
  have hT : IsCompact T := isCompact_Icc
  have h₂ : ∀ᶠ n in atTop, (x n,y n) ∈ T ×ˢ T := by
    filter_upwards [h₁] with n hn
    exact ⟨box_mem (hx n) (C := C) (by rw [(hxy n).2.2.2.1]; exact hn),
      box_mem (hy n) (C := C) (by rw [(hxy n).2.2.2.2]; exact hn)⟩
  obtain ⟨p,_,σ,hσ,hs⟩ := (hT.prod hT).tendsto_subseq' h₂.frequently
  have hx' : Tendsto (x ∘ σ) atTop (𝓝 p.1) := hs.fst_nhds
  have hy' : Tendsto (y ∘ σ) atTop (𝓝 p.2) := hs.snd_nhds
  have hl := hq.comp hσ.tendsto_atTop
  have lx := limit_shape (q := ray A B t) (fun n => hx (σ n)) hx'
    (hl.congr' (Eventually.of_forall (fun n => (hxy (σ n)).2.2.2.1.symm)))
  have ly := limit_shape (q := ray A B t) (fun n => hy (σ n)) hy'
    (hl.congr' (Eventually.of_forall (fun n => (hxy (σ n)).2.2.2.2.symm)))
  have disjoint : ∀ V ∈ 𝓝 p.1, V ∈ 𝓝 p.2 → InjOn phi (D ∩ V) → False := by
    intro V hv hw hin
    obtain ⟨n,hn,hn'⟩ := ((hx'.eventually (eventually_mem_set.mpr hv)).and
      (hy'.eventually (eventually_mem_set.mpr hw))).exists
    exact (hxy (σ n)).2.2.1 (hin ⟨hx _,hn⟩ ⟨hy _,hn'⟩
      ((hxy (σ n)).2.2.2.1.trans (hxy (σ n)).2.2.2.2.symm))
  have ht : 0 ≤ t := ge_of_tendsto' hft (fun n => (hf n).1.le)
  rcases ht.eq_or_lt with hzero|hpos
  · obtain ⟨V,hV,hi⟩ := ordered_near_sphere
    have hx0 := lx.2.2.2 (by simp [ray,← hzero]) (by simp [ray,← hzero])
    have hy0 := ly.2.2.2 (by simp [ray,← hzero]) (by simp [ray,← hzero])
    exact (disjoint V (by rw [hx0]; exact hV) (by rw [hy0]; exact hV) hi).elim
  have ux := limit_in_U hpos hA lx.1 lx.2.1 lx.2.2.1
  have uy := limit_in_U hpos hA ly.1 ly.2.1 ly.2.2.1
  refine ⟨hpos,p.1,p.2,ux,uy,?_,lx.2.2.1,ly.2.2.1⟩
  intro he
  obtain ⟨V,hV,hi⟩ := local_injection h (on_ray hA hB hpos ux lx.2.2.1)
  exact disjoint V hV (he ▸ hV) (hi.mono inter_subset_right)

/-- A second proof of injectivity using the ramified complex inverse and real continuation. -/
theorem continuation_injective (h : regular) : InjOn phi D := by
  intro x hx y hy he
  by_contra hne
  let A := (phi x).1
  let B := (phi x).2
  have hA : 0 < A := hx.2.1
  have hB : 0 ≤ B := hx.2.2
  have hcl : IsClopen (bad A B) := ⟨bad_closed h hA hB,bad_open h hA hB⟩
  have h₁ : phi x = ray A B 1 := by simp [ray,A,B]
  have hfull := hcl.eq_univ ⟨1,one_pos,x,y,hx.1,hy.1,hne,h₁,he.symm.trans h₁⟩
  have : (0:ℝ) ∈ bad A B := by rw [hfull]; exact mem_univ _
  exact (lt_irrefl (0:ℝ)) this.1

/-- A convergent sequence of parameters admits a subsequence of converging
real lifts, even when the limit is the branch value. -/
lemma compact_lift {X : ℕ → Plane} {q : Plane} (h : ∀ n, X n ∈ D)
    (hq : Tendsto (phi ∘ X) atTop (𝓝 q)) :
    ∃ x : Plane, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (X ∘ σ) atTop (𝓝 x) ∧
      0 < x.1 ∧ x.1 ≤ x.2 ∧ phi x = q ∧ (q.1 = 0 → q.2 = 0 → x = (1,1)) := by
  let C := bound q + 1
  have hs := (bound_cont.continuousAt.tendsto.comp hq).eventually
    (ge_mem_nhds (show bound q < C by unfold C; linarith))
  let T := box (max 2 (16*C))
  have hT : IsCompact T := isCompact_Icc
  have hm : ∀ᶠ n in atTop, X n ∈ T := hs.mono (fun n hn => box_mem (h n) hn)
  obtain ⟨x,_,σ,hσ,hx⟩ := hT.tendsto_subseq' hm.frequently
  exact ⟨x,σ,hσ,hx,limit_shape (fun n => h (σ n)) hx (hq.comp hσ.tendsto_atTop)⟩

end Ellipsoid.Germs
