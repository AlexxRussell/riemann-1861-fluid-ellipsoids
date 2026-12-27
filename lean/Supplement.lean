import Riemann

/-! ## CMean -/

/-!
The complex duplication mean. A direct uniform estimate avoids interchanging a
complex limit with the integral. The principal roots stay in a common sector.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.CMean

def root (z : ℂ) := z ^ (2⁻¹ : ℂ)

lemma root_sq (z : ℂ) : (root z)^2 = z := by
  simpa only [Nat.cast_ofNat,root] using Complex.cpow_nat_inv_pow z (by norm_num : (2:ℕ) ≠ 0)

lemma real_root {x : ℝ} (hx : 0 ≤ x) : root x = ↑(Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hx]
  simp [root]

lemma root_abs (z : ℂ) : ‖root z‖^2 = ‖z‖ := by rw [← norm_pow,root_sq]

private lemma sector {z : ℂ} (hz : 0 < z.re) : |(root z).im| < (root z).re := by
  have hp : 0 ≤ (root z).re := by rw [root,Complex.cpow_inv_two_re]; positivity
  have he := congrArg Complex.re (root_sq z)
  rw [sq,Complex.mul_re] at he
  apply (sq_lt_sq₀ (abs_nonneg _) hp).mp
  rw [sq_abs]
  nlinarith

private lemma sectors {z u : ℂ} (hz : 0 < z.re) (hu : 0 < u.re) :
    |(root z).im * (root u).im| < (root z).re * (root u).re := by
  rw [abs_mul]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (sector hz).le (sector hu) (abs_nonneg _)
    ((abs_nonneg _).trans_lt (sector hz))

private lemma root_close {z u : ℂ} (hz : 0 < z.re) (hu : 0 < u.re) :
    ‖root z - root u‖^2 ≤ ‖z-u‖ := by
  have hm : ‖root z-root u‖ ≤ ‖root z+root u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    linarith only [(abs_lt.mp (sectors hz hu)).1]
  calc
    _ ≤ ‖root z-root u‖*‖root z+root u‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ = _ := by rw [← norm_mul,
      show (root z-root u)*(root z+root u) = (root z)^2-(root u)^2 by ring,root_sq,root_sq]

structure Trio where
  x : ℂ
  y : ℂ
  z : ℂ

def accept (M : ℝ) (x : ℂ) := 0 < x.re ∧ ‖x‖ ≤ M^2

def Good (M : ℝ) (t : Trio) := accept M t.x ∧ accept M t.y ∧ accept M t.z

def ell (t : Trio) := root t.x*root t.y + root t.y*root t.z + root t.z*root t.x
def step (t : Trio) : Trio := ⟨(t.x+ell t)/4,(t.y+ell t)/4,(t.z+ell t)/4⟩

def iterate (t : Trio) : ℕ → Trio
  | 0 => t
  | n+1 => step (iterate t n)

lemma root_small {M : ℝ} {x : ℂ} (hM : 0 < M) (h : accept M x) : ‖root x‖ ≤ M :=
  (sq_le_sq₀ (norm_nonneg _) hM.le).mp ((root_abs _).trans_le h.2)

private lemma cross_good {M : ℝ} {x y : ℂ} (hM : 0 < M) (h : accept M x) (k : accept M y) :
    accept M (root x * root y) := by
  constructor
  · rw [Complex.mul_re]
    exact sub_pos.mpr ((le_abs_self _).trans_lt (sectors h.1 k.1))
  · rw [norm_mul,sq]
    exact mul_le_mul (root_small hM h) (root_small hM k) (norm_nonneg _) hM.le

lemma Good.step {M : ℝ} {t : Trio} (h : Good M t) (hM : 0 < M) : Good M (step t) := by
  have hu := cross_good hM h.1 h.2.1
  have hv := cross_good hM h.2.1 h.2.2
  have hw := cross_good hM h.2.2 h.1
  have hpos : 0 < (ell t).re := by
    simp only [ell, Complex.add_re]
    exact add_pos (add_pos hu.1 hv.1) hw.1
  have hn : ‖ell t‖ ≤ 3*M^2 := by
    unfold ell
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hu.2 hv.2)) hw.2).trans ?_)
    linarith
  have hh (u : ℂ) (h : accept M u) : accept M ((u+ell t)/4) := by
    constructor
    · rw [show (u+ell t)/4 = ((u+ell t)/((4:ℝ):ℂ)) by norm_num,Complex.div_ofReal_re,
        Complex.add_re]
      exact div_pos (add_pos h.1 hpos) (by norm_num)
    · rw [norm_div]
      norm_num
      linarith only [norm_add_le u (ell t), h.2, hn]
  exact ⟨hh _ h.1,hh _ h.2.1,hh _ h.2.2⟩

lemma good_n {M : ℝ} {t : Trio} (hM : 0 < M) (h : Good M t) (n : ℕ) :
    Good M (iterate t n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.step hM

def spread (t : Trio) := max ‖t.x-t.z‖ ‖t.y-t.z‖

private lemma spread_n {M : ℝ} {t : Trio} (h : Good M t) (n : ℕ) :
    spread (iterate t n) ≤ (2*M*(1/2)^n)^2 := by
  induction n with
  | zero =>
    simp only [iterate,spread,pow_zero,mul_one,max_le_iff]
    constructor
    · linarith only [norm_sub_le t.x t.z,h.1.2,h.2.2.2,sq_nonneg M]
    · linarith only [norm_sub_le t.y t.z,h.2.1.2,h.2.2.2,sq_nonneg M]
  | succ n ih =>
    simp only [iterate,step,spread,div_sub_div_same,add_sub_add_right_eq_sub,norm_div]
    norm_num
    unfold spread at ih
    rcases max_le_iff.mp ih with ⟨hx,hy⟩
    rw [pow_succ (1/2:ℝ) n]
    constructor <;> linarith

lemma step_bound {M : ℝ} (hM : 0 < M) {t : Trio} (h : Good M t) (n : ℕ) :
    dist (iterate t n).z (iterate t (n+1)).z ≤ (2*M^2)*(1/2)^n := by
  let s := iterate t n
  let C := 2*M*(1/2)^n
  have hc : 0 ≤ C := by unfold C; positivity
  have hs : Good M s := good_n hM h n
  have hx : ‖root s.x-root s.z‖ ≤ C := by
    apply (sq_le_sq₀ (norm_nonneg _) hc).mp
    exact (root_close hs.1.1 hs.2.2.1).trans ((le_max_left _ _).trans (spread_n h n))
  have hy : ‖root s.y-root s.z‖ ≤ C := by
    apply (sq_le_sq₀ (norm_nonneg _) hc).mp
    exact (root_close hs.2.1.1 hs.2.2.1).trans ((le_max_right _ _).trans (spread_n h n))
  let r := (root s.x-root s.z)*(root s.y+root s.z)
  let q := 2 * root s.z * (root s.y-root s.z)
  have hr : ‖r‖ ≤ C*(M+M) := by
    unfold r
    rw [norm_mul]
    exact mul_le_mul hx ((norm_add_le _ _).trans
      (add_le_add (root_small hM hs.2.1) (root_small hM hs.2.2))) (norm_nonneg _) hc
  have hq : ‖q‖ ≤ 2*M*C := by
    unfold q
    rw [norm_mul,norm_mul]
    norm_num
    gcongr
    exact root_small hM hs.2.2
  have he : (step s).z-s.z = (r+q)/4 := by
    simp only [step,ell,r,q]
    linear_combination (3/4:ℂ) * root_sq s.z
  change dist s.z (step s).z ≤ _
  rw [dist_comm,dist_eq_norm,he,norm_div]
  norm_num
  have hn := (norm_add_le r q).trans (add_le_add hr hq)
  unfold C at hn
  linarith

def mean (t : Trio) := limUnder atTop (fun n => (iterate t n).z)

lemma converges {M : ℝ} (hM : 0 < M) {t : Trio} (h : Good M t) :
    Tendsto (fun n => (iterate t n).z) atTop (𝓝 (mean t)) :=
  (cauchySeq_of_le_geometric (1/2) (2*M^2) (by norm_num) (step_bound hM h)).tendsto_limUnder

lemma uniform {M : ℝ} (hM : 0 < M) {s : Set ℂ} {T : ℂ → Trio}
    (h : ∀ z ∈ s, Good M (T z)) :
    TendstoUniformlyOn (fun n z => (iterate (T z) n).z) (fun z => mean (T z)) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hv : Tendsto (fun n : ℕ => (2*M^2)*(1/2)^n / (1-1/2:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul
        (2*M^2)).div_const (1-1/2))
  filter_upwards [hv.eventually (gt_mem_nhds hε)] with n hn
  intro z hz
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1/2) (2*M^2) (by norm_num) (step_bound hM (h z hz))
    (converges hM (h z hz)) n).trans_lt hn

end Ellipsoid.CMean

end

/-! ## MeanAnalytic -/

/-! The locally uniform limit is holomorphic and agrees with the real mean. -/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.CMean

def RealTrio (t : Triple) : Trio := ⟨t.x,t.y,t.z⟩

lemma real_shift {t : Triple} (h : t.Pos) : ell (RealTrio t) = ↑(shift t.x t.y t.z) := by
  simp only [ell,RealTrio,shift,Real.sqrt_mul h.1.le,Real.sqrt_mul h.2.1.le,
    Real.sqrt_mul h.2.2.le,real_root h.1.le,real_root h.2.1.le,real_root h.2.2.le,
    Complex.ofReal_add,Complex.ofReal_mul]

lemma real_step {t : Triple} (h : t.Pos) : step (RealTrio t) = RealTrio t.step := by
  simp only [step, real_shift h]
  simp [RealTrio,Triple.step]

lemma real_iterate {t : Triple} (h : t.Pos) (n : ℕ) :
    iterate (RealTrio t) n = RealTrio (t.seq n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,ih,real_step (h.seq n),Triple.seq]

lemma real_mean {t : Triple} (h : t.Pos) : mean (RealTrio t) = ↑t.mean := by
  apply Tendsto.limUnder_eq
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (Triple.tendsto_z integralLaws h)
  simp only [real_iterate h]
  exact ht

structure A3 (T : ℂ → Trio) (z : ℂ) : Prop where
  x : AnalyticAt ℂ (fun u => (T u).x) z
  y : AnalyticAt ℂ (fun u => (T u).y) z
  zed : AnalyticAt ℂ (fun u => (T u).z) z

lemma aroot {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (hp : 0 < (f z).re) :
    AnalyticAt ℂ (fun u => root (f u)) z :=
  h.cpow analyticAt_const (Complex.mem_slitPlane_iff.mpr (Or.inl hp))

lemma A3.next {T : ℂ → Trio} {z : ℂ} (h : A3 T z) {M : ℝ} (hg : Good M (T z)) :
    A3 (fun u => step (T u)) z := by
  have hx := aroot h.x hg.1.1
  have hy := aroot h.y hg.2.1.1
  have hz := aroot h.zed hg.2.2.1
  have hl : AnalyticAt ℂ (fun u => ell (T u)) z :=
    ((hx.mul hy).add (hy.mul hz)).add (hz.mul hx)
  exact ⟨(h.x.add hl).div_const,(h.y.add hl).div_const,(h.zed.add hl).div_const⟩

lemma A3.iterated {T : ℂ → Trio} {z : ℂ} (h : A3 T z) {M : ℝ} (hM : 0 < M)
    (hg : Good M (T z)) (n : ℕ) :
    A3 (fun u => iterate (T u) n) z := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next (good_n hM hg n)

private lemma acc_near {f : ℂ → ℂ} {M : ℝ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hp : 0 < (f z).re) (hm : ‖f z‖ < M^2) :
    ∀ᶠ u in 𝓝 z, accept M (f u) := by
  have hc := Complex.continuous_re.continuousAt.comp hf.continuousAt
  exact (hc.eventually (lt_mem_nhds hp)).and (hf.continuousAt.norm.eventually (ge_mem_nhds hm))

lemma A3.near {T : ℂ → Trio} {z : ℂ} (h : A3 T z)
    (hx : 0 < (T z).x.re) (hy : 0 < (T z).y.re) (hz : 0 < (T z).z.re) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ r in 𝓝 z, Good M (T r) ∧ A3 T r := by
  let M := Real.sqrt (‖(T z).x‖+‖(T z).y‖+‖(T z).z‖+1)
  have hp : 0 < M := by unfold M; positivity
  have he : M^2 = ‖(T z).x‖+‖(T z).y‖+‖(T z).z‖+1 := Real.sq_sqrt (by positivity)
  have ha : ∀ᶠ r in 𝓝 z, A3 T r := by
    filter_upwards [h.x.eventually_analyticAt,h.y.eventually_analyticAt,h.zed.eventually_analyticAt]
      with r h1 h2 h3
    exact ⟨h1,h2,h3⟩
  refine ⟨M,hp,Eventually.and ?_ ha⟩
  refine (acc_near h.x hx ?_).and ((acc_near h.y hy ?_).and (acc_near h.zed hz ?_))
  all_goals linarith [norm_nonneg (T z).x,norm_nonneg (T z).y,norm_nonneg (T z).z]

lemma analytic_mean {T : ℂ → Trio} {z : ℂ} (h : A3 T z)
    (hx : 0 < (T z).x.re) (hy : 0 < (T z).y.re) (hz : 0 < (T z).z.re) :
    AnalyticAt ℂ (fun v => mean (T v)) z := by
  obtain ⟨M,hM,hg⟩ := h.near hx hy hz
  obtain ⟨s,hs,ho,hz⟩ := eventually_nhds_iff.mp hg
  have hu := uniform (T := T) (s := s) hM (fun v hv => (hs v hv).1)
  have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun v => (iterate (T v) n).z) s := by
    filter_upwards with n
    intro v hv
    exact (((hs v hv).2.iterated hM (hs v hv).1 n).zed.differentiableAt).differentiableWithinAt
  exact (hu.tendstoLocallyUniformlyOn.differentiableOn hd ho).analyticAt (ho.mem_nhds hz)

end Ellipsoid.CMean

end

/-! ## MeanBound -/

/-! Modulus estimates for the symmetric recurrence and its initial values. -/
noncomputable section
open Set Filter Topology Real
namespace Ellipsoid.CMean

structure Major (t : Trio) (u : Triple) : Prop where
  pos : u.Pos
  s : ‖t.x+t.y‖ ≤ u.x+u.y
  p : ‖t.x*t.y‖ ≤ u.x*u.y
  z : ‖t.z‖ ≤ u.z

lemma Major.ell_bound {t : Trio} {u : Triple} (h : Major t u) :
    ‖ell t‖ ≤ shift u.x u.y u.z := by
  have he : ell t = root t.x * root t.y + root t.z * (root t.x + root t.y) := by
    unfold ell
    ring
  rw [he,shift_symmetric h.pos]
  have hxy : ‖root t.x * root t.y‖ ≤ √(u.x*u.y) := by
    apply le_sqrt_of_sq_le
    rw [← norm_pow,mul_pow,root_sq,root_sq]
    exact h.p
  refine (norm_add_le _ _).trans (add_le_add hxy (le_sqrt_of_sq_le ?_))
  rw [norm_mul,mul_pow,root_abs]
  refine mul_le_mul h.z ?_ (sq_nonneg _) h.pos.2.2.le
  have hs : (root t.x + root t.y)^2 = t.x + t.y + 2 * (root t.x * root t.y) := by
    rw [add_sq,root_sq,root_sq]
    ring
  rw [← norm_pow,hs]
  refine (norm_add_le _ _).trans (add_le_add h.s ?_)
  rw [norm_mul]
  norm_num
  rwa [norm_mul] at hxy

lemma Major.next {t : Trio} {u : Triple} (h : Major t u) : Major (step t) u.step := by
  let L := shift u.x u.y u.z
  have hl : ‖ell t‖ ≤ L := h.ell_bound
  have hp := (norm_nonneg _).trans hl
  refine ⟨h.pos.step,?_,?_,?_⟩
  · change ‖(t.x+ell t)/4+(t.y+ell t)/4‖ ≤ (u.x+L)/4+(u.y+L)/4
    rw [show (t.x+ell t)/4+(t.y+ell t)/4 = (t.x+t.y+(ell t+ell t))/4 by ring,
        norm_div]
    norm_num
    linarith only [norm_add_le (t.x+t.y) (ell t+ell t),norm_add_le (ell t) (ell t),h.s,hl]
  · change ‖(t.x+ell t)/4*((t.y+ell t)/4)‖ ≤ (u.x+L)/4*((u.y+L)/4)
    rw [show (t.x+ell t)/4*((t.y+ell t)/4) =
      (t.x*t.y + (t.x+t.y)*ell t + (ell t)^2)/16 by ring,norm_div]
    have h1 := norm_add_le (t.x*t.y + (t.x+t.y)*ell t) ((ell t)^2)
    have h2 := norm_add_le (t.x*t.y) ((t.x+t.y)*ell t)
    have h3 : ‖(t.x+t.y)*ell t‖ ≤ (u.x+u.y)*L := by
      rw [norm_mul]
      exact mul_le_mul h.s hl (norm_nonneg _) ((norm_nonneg _).trans h.s)
    have h4 : ‖ell t ^ 2‖ ≤ L^2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hl _
    norm_num
    linarith only [h1,h2,h.p,h3,h4]
  · change ‖(t.z+ell t)/4‖ ≤ (u.z+L)/4
    rw [norm_div]
    norm_num
    linarith only [norm_add_le t.z (ell t),h.z,hl]

lemma Major.nth {t : Trio} {u : Triple} (h : Major t u) (n : ℕ) :
    Major (iterate t n) (u.seq n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next

lemma Major.limit {t : Trio} {u : Triple} (h : Major t u) {M : ℝ} (hm : 0 < M) (hg : Good M t) :
    ‖mean t‖ ≤ u.mean :=
  le_of_tendsto_of_tendsto' (converges hm hg).norm (Triple.tendsto_z integralLaws h.pos)
    (fun n => (h.nth n).z)

/-- First duplication expressed through the symmetric variables. -/
def first (s p c : ℂ) : Trio :=
  let d := root (s^2-4*p)
  ⟨s*(s-d+2*c)/8, s*(s+d+2*c)/8, (p+s*c+c^2)/4⟩

lemma initial_s (s p c : ℂ) :
    (first s p c).x+(first s p c).y = (s^2+2*s*c)/4 := by simp only [first]; ring

lemma initial_p (s p c : ℂ) :
    (first s p c).x*(first s p c).y = s^2*(p+s*c+c^2)/16 := by
  simp only [first]
  linear_combination -(s^2/64) * root_sq (s^2-4*p)

private lemma real_first_aux {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    first ↑(a+b) ↑(a*b) ↑((a*b)⁻¹) =
      RealTrio (Triple.step ⟨a^2,b^2,((a*b)⁻¹)^2⟩) := by
  have hb := ha.trans hab
  have hh : root ((↑(a+b) : ℂ)^2-4*↑(a*b)) = ↑(b-a) := by
    rw [show ((↑(a+b) : ℂ)^2-4*↑(a*b)) = ↑((b-a)^2) by push_cast; ring,
      real_root (sq_nonneg _),Real.sqrt_sq (sub_nonneg.mpr hab.le)]
  have hs : shift (a^2) (b^2) (((a*b)⁻¹)^2) =
      a*b + b*(a*b)⁻¹ + (a*b)⁻¹*a := by
    simp only [shift,← mul_pow,Real.sqrt_sq (mul_pos ha hb).le,
      Real.sqrt_sq (show 0 ≤ b*(a*b)⁻¹ by positivity),
      Real.sqrt_sq (show 0 ≤ (a*b)⁻¹*a by positivity)]
  simp only [first,hh,RealTrio,Triple.step,hs,Trio.mk.injEq]
  push_cast
  constructor
  · ring
  constructor <;> ring

lemma real_first {w : Plane} (hw : w ∈ H) :
    first ↑(exp w.1) ↑(exp w.2) ↑((exp w.2)⁻¹) = RealTrio (start w).step := by
  rw [← (axes_values hw).1,← (axes_values hw).2]
  exact real_first_aux (axes_mem hw).1 (axes_mem hw).2

lemma first_major {w : Plane} (hw : w ∈ H) {s p c : ℂ}
    (hs : ‖s‖ = exp w.1) (hp : ‖p‖ = exp w.2) (hc : ‖c‖ = (exp w.2)⁻¹) :
    Major (first s p c) (start w).step := by
  let S := exp w.1
  let P := exp w.2
  let C := (exp w.2)⁻¹
  have ht : ‖p+s*c+c^2‖ ≤ P+S*C+C^2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,hc]
    refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
    rw [norm_mul,hs,hp,hc]
  have hu := (start_pos hw).step
  have hz : (start w).step.z = (P+S*C+C^2)/4 := by
    have he := congrArg Trio.z (real_first hw)
    apply Complex.ofReal_injective
    push_cast
    exact he.symm
  have hl : (start w).step.x+(start w).step.y = (S^2+2*S*C)/4 := by
    have he := initial_s (↑S) (↑P) (↑C)
    rw [real_first hw] at he
    apply Complex.ofReal_injective
    push_cast
    exact he
  have hv : (start w).step.x*(start w).step.y = S^2*(P+S*C+C^2)/16 := by
    have he := initial_p (↑S) (↑P) (↑C)
    rw [real_first hw] at he
    apply Complex.ofReal_injective
    push_cast
    exact he
  refine ⟨hu,?_,?_,?_⟩
  · rw [hl,initial_s,norm_div]
    have he := norm_add_le (s^2) (2*s*c)
    rw [norm_pow,norm_mul,norm_mul,hs,hc] at he
    norm_num at he ⊢
    exact div_le_div_of_nonneg_right he (by norm_num)
  · rw [hv,initial_p,norm_div,norm_mul,norm_pow,hs]
    norm_num
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (by norm_num)
  · rw [hz]
    change ‖(p+s*c+c^2)/4‖ ≤ _
    rw [norm_div]
    norm_num
    exact div_le_div_of_nonneg_right ht (by norm_num)

end Ellipsoid.CMean

end

/-! ## Imaginary -/

/-! A holomorphic extension along every affine log-direction and the modulus inequality. -/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.CMean

def lin (a b : ℝ) (z : ℂ) := Complex.exp ((a:ℂ)+z*b)

def data (w d : Plane) (z : ℂ) :=
  first (lin w.1 d.1 z) (lin w.2 d.2 z) (lin (-w.2) (-d.2) z)

def Z (w d : Plane) (z : ℂ) := mean (data w d z)
def potential (w d : Plane) (z : ℂ) := (R 1 1 1 : ℂ) / root (Z w d z)

private lemma lin_real (a b t : ℝ) : lin a b t = ↑(Real.exp (a+t*b)) := by
  simp [lin]

private lemma lin_imag (a b t : ℝ) : ‖lin a b (↑t*Complex.I)‖ = Real.exp a := by
  simp [lin, Complex.norm_exp]

private lemma data_real {w d : Plane} {t : ℝ} (ht : w + t • d ∈ H) :
    data w d t = RealTrio (start (w+t • d)).step := by
  rw [← real_first ht]
  simp only [data,lin_real,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,show -w.2 + t*(-d.2) = -(w.2+t*d.2) by ring,Real.exp_neg]

private lemma data_zero {w : Plane} (hw : w ∈ H) (d : Plane) :
    data w d 0 = RealTrio (start w).step := by
  simpa using data_real (w := w) (d := d) (t := 0) (by simpa)

private lemma lin_analytic (a b : ℝ) : AnalyticAt ℂ (lin a b) 0 := by
  unfold lin
  exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).cexp'

private lemma data_analytic {w : Plane} (hw : w ∈ H) (d : Plane) : A3 (data w d) 0 := by
  have hs := lin_analytic w.1 d.1
  have hp := lin_analytic w.2 d.2
  have hc := lin_analytic (-w.2) (-d.2)
  have hv : 0 < ((lin w.1 d.1 0)^2 - 4*lin w.2 d.2 0).re := by
    have he : (lin w.1 d.1 0)^2 - 4*lin w.2 d.2 0 =
        Complex.ofReal ((Real.exp w.1)^2 - 4*Real.exp w.2) := by simp [lin]
    rw [he,Complex.ofReal_re]
    exact sub_pos.mpr hw
  have hd := aroot ((hs.pow 2).sub ((analyticAt_const (v := (4:ℂ))).mul hp)) hv
  have h2 := (analyticAt_const (v := (2:ℂ))).mul hc
  exact ⟨(hs.mul ((hs.sub hd).add h2)).div_const,
    (hs.mul ((hs.add hd).add h2)).div_const,
    ((hp.add (hs.mul hc)).add (hc.pow 2)).div_const⟩

private lemma pos3 {w : Plane} (hw : w ∈ H) (d : Plane) :
    0 < (data w d 0).x.re ∧ 0 < (data w d 0).y.re ∧ 0 < (data w d 0).z.re := by
  rw [data_zero hw]
  simpa only [RealTrio,Complex.ofReal_re,Triple.Pos] using (start_pos hw).step

lemma mean_step {t : Triple} (ht : t.Pos) : t.step.mean = t.mean := by
  have he : t.step.value = t.value := Triple.value_seq integralLaws ht 1
  rw [Triple.mean,Triple.mean,he]

private lemma Z_real {w d : Plane} {t : ℝ} (ht : w + t • d ∈ H) :
    Z w d t = ↑(start (w+t • d)).mean := by
  rw [Z,data_real ht,real_mean (start_pos ht).step,mean_step (start_pos ht)]

private lemma Z_zero {w : Plane} (hw : w ∈ H) (d : Plane) :
    Z w d 0 = ↑(start w).mean := by
  rw [Z,data_zero hw,real_mean (start_pos hw).step,mean_step (start_pos hw)]

lemma analytic_Z {w : Plane} (hw : w ∈ H) (d : Plane) : AnalyticAt ℂ (Z w d) 0 :=
  analytic_mean (data_analytic hw d) (pos3 hw d).1 (pos3 hw d).2.1 (pos3 hw d).2.2

lemma imaginary_bound {w : Plane} (hw : w ∈ H) (d : Plane) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖Z w d (↑t*Complex.I)‖ ≤ (start w).mean := by
  obtain ⟨M,hM,h⟩ := (data_analytic hw d).near (pos3 hw d).1 (pos3 hw d).2.1 (pos3 hw d).2.2
  have ht : Tendsto (fun t : ℝ => ↑t*Complex.I) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => ↑t*Complex.I) by fun_prop).tendsto 0
  filter_upwards [ht.eventually h] with t hv
  have hb : Major (data w d (↑t*Complex.I)) (start w).step :=
    first_major hw (lin_imag _ _ t) (lin_imag _ _ t) (by rw [lin_imag,Real.exp_neg])
  exact (hb.limit hM hv.1).trans_eq (mean_step (start_pos hw))

lemma potential_real {w d : Plane} {t : ℝ} (ht : w + t • d ∈ H) :
    potential w d t = ↑(grav (axes (w+t • d))) := by
  have hp := grav_pos integralLaws (axes_mem ht)
  have hr : 0 < R 1 1 1 := R_pos one_pos one_pos one_pos
  rw [potential,Z_real ht,real_root (mean_pos integralLaws ht).le,← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  change R 1 1 1 / Real.sqrt ((R 1 1 1 / grav (axes (w+t • d)))^2) = _
  rw [Real.sqrt_sq (div_pos hr hp).le]
  field_simp

lemma potential_zero {w : Plane} (hw : w ∈ H) (d : Plane) :
    potential w d 0 = ↑(grav (axes w)) := by
  simpa using potential_real (w := w) (d := d) (t := 0) (by simpa)

lemma potential_analytic {w : Plane} (hw : w ∈ H) (d : Plane) :
    AnalyticAt ℂ (potential w d) 0 := by
  have hr : 0 < (Z w d 0).re := by
    rw [Z_zero hw,Complex.ofReal_re]
    exact mean_pos integralLaws hw
  have hn : root (Z w d 0) ≠ 0 := by
    rw [Z_zero hw,real_root (mean_pos integralLaws hw).le]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mean_pos integralLaws hw)).ne'
  exact analyticAt_const.div (aroot (analytic_Z hw d) hr) hn

theorem modulus_bound {w : Plane} (hw : w ∈ H) (d : Plane) :
    ∀ᶠ t : ℝ in 𝓝 0, grav (axes w) ≤ ‖potential w d (↑t*Complex.I)‖ := by
  have hp := grav_pos integralLaws (axes_mem hw)
  have ht : Tendsto (fun t : ℝ => ↑t*Complex.I) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => ↑t*Complex.I) by fun_prop).tendsto 0
  have hn : Z w d 0 ≠ 0 := by
    rw [Z_zero hw]
    exact Complex.ofReal_ne_zero.mpr (mean_pos integralLaws hw).ne'
  have he : grav (axes w) = ‖potential w d 0‖ := by
    rw [potential_zero hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  filter_upwards [ht.eventually ((analytic_Z hw d).continuousAt.eventually_ne hn),
    imaginary_bound hw d] with t hh h
  have hr : root (Z w d (↑t*Complex.I)) ≠ 0 := by
    intro h0
    apply hh
    rw [← root_sq (Z w d (↑t*Complex.I)),h0]
    norm_num
  rw [he,potential,potential,norm_div,norm_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hr)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [root_abs,root_abs,Z_zero hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
    (mean_pos integralLaws hw)]
  exact h

theorem directional_extension {w : Plane} (hw : w ∈ H) (d : Plane) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, g (t:ℂ) = ↑(grav (axes (w+t • d)))) ∧
      (∀ᶠ t : ℝ in 𝓝 0, grav (axes w) ≤ ‖g (↑t*Complex.I)‖) := by
  refine ⟨potential w d,potential_analytic hw d,?_,modulus_bound hw d⟩
  have hc : Continuous (fun t : ℝ => w+t • d) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (open_H.eventually_mem
    (show w+(0:ℝ) • d ∈ H by simpa))] with t ht
  exact potential_real ht

end Ellipsoid.CMean

#print axioms Ellipsoid.CMean.directional_extension

end

/-! ## Harmonic -/

/-!
The real and imaginary second derivatives of the real part of a holomorphic
function have opposite signs. This supplies the local curvature input without
using a real midpoint inequality for the gravitational integral.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.CMean

def lineRe (f : ℂ → ℂ) (e : ℂ) (t : ℝ) := (f (↑t*e)).re

private lemma lineRe_smooth {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (e : ℂ) :
    ContDiffAt ℝ 2 (lineRe f e) 0 := by
  have he : ContDiffAt ℂ 2 (fun z : ℂ => z*e) ((0:ℝ) : ℂ) := by fun_prop
  have hh : ContDiffAt ℂ 2 f (((0:ℝ) : ℂ)*e) := by simpa using
    (h.contDiffAt (n := 2))
  exact (hh.comp ((0:ℝ):ℂ) (f := fun z : ℂ => z*e) he).real_of_complex

private lemma lineRe_deriv {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (e : ℂ) :
    deriv (deriv (lineRe f e)) 0 = (deriv (deriv f) 0 * e^2).re := by
  have ht : Tendsto (fun t : ℝ => ↑t*e) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => ↑t*e) by fun_prop).tendsto 0
  have hi : deriv (lineRe f e) =ᶠ[𝓝 (0:ℝ)] (fun t : ℝ => (deriv f (↑t*e)*e).re) := by
    filter_upwards [ht.eventually h.eventually_analyticAt] with t ho
    have hd := ho.differentiableAt.hasDerivAt.comp (t:ℂ) (hasDerivAt_mul_const e)
    exact hd.real_of_complex.deriv
  rw [hi.deriv_eq]
  have hd := h.deriv.differentiableAt.hasDerivAt.comp_of_eq ((0:ℝ):ℂ)
    (hasDerivAt_mul_const e) (by simp)
  have hj := (hd.mul_const e).real_of_complex.deriv
  simpa only [Function.comp_def,mul_assoc,sq] using hj

private lemma axis_max {g : ℂ → ℂ} (h : AnalyticAt ℂ g 0)
    (hm : ∀ᶠ t : ℝ in 𝓝 0, (g 0).re ≤ lineRe g Complex.I t) :
    deriv (deriv (lineRe g 1)) 0 ≤ 0 := by
  have hn : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have hs := lineRe_smooth h Complex.I
  have hz : ContDiffAt ℝ 2 (fun _ : ℝ => (0:ℝ)) 0 := contDiffAt_const
  have he : lineRe g Complex.I 0 = (g 0).re := by simp [lineRe]
  have hb : deriv (deriv (fun t => 0 - lineRe g Complex.I t)) 0 ≤ 0 := by
    apply second_nonpos_of_mid (hz.sub hs)
    filter_upwards [hm,hn.eventually hm] with t ht hu
    rw [he]
    linarith
  rw [second_sub hz hs,lineRe_deriv h] at hb
  rw [lineRe_deriv h]
  simpa [Complex.I_sq] using hb

theorem log_curvature_imaginary {w : Plane} (hw : w ∈ H) (d : Plane) :
    fderiv ℝ (fderiv ℝ (fun v => Real.log (grav (axes v)))) w d d ≤ 0 := by
  obtain ⟨f,hf,hr,hi⟩ := directional_extension hw d
  have hp := grav_pos integralLaws (axes_mem hw)
  have he : f 0 = ↑(grav (axes w)) := by simpa using hr.self_of_nhds
  have ha := hf.clog (by
    rw [he]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hp)))
  have hm : ∀ᶠ t : ℝ in 𝓝 0, (Complex.log (f 0)).re ≤
      lineRe (fun z => Complex.log (f z)) Complex.I t := by
    filter_upwards [hi] with t ht
    rw [Complex.log_re,he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,lineRe,Complex.log_re]
    exact Real.log_le_log hp ht
  have hq := axis_max ha hm
  have hc : ContinuousAt (fun t : ℝ => w+t • d) 0 := by fun_prop
  have hm' : ∀ᶠ t : ℝ in 𝓝 0, w+t • d ∈ H := hc.eventually (open_H.eventually_mem (by simpa))
  have heq : lineRe (fun z => Complex.log (f z)) 1 =ᶠ[𝓝 0]
      fun t : ℝ => Real.log (grav (axes (w+t • d))) := by
    filter_upwards [hr,hm'] with t ht hv
    rw [lineRe,mul_one,Complex.log_re,ht,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (grav_pos integralLaws (axes_mem hv))]
  have hs : ContDiffAt ℝ 2 (fun v => Real.log (grav (axes v))) w :=
    ((grav_smooth (axes_mem hw)).comp w (axes_smooth hw)).log hp.ne'
  rw [heq.deriv.deriv_eq,line_second_zero d hs] at hq
  exact hq

end Ellipsoid.CMean

#print axioms Ellipsoid.CMean.log_curvature_imaginary

end

/-! ## ComplexRoute -/

/-!
For the continuation argument one can also obtain local regularity entirely
from imaginary displacements. This route does not use log concavity from
real midpoints or global minimization in the ordered real chamber.
-/
noncomputable section
open Real Set Filter Topology

namespace Ellipsoid.CMean

private lemma lower_curvature {w : Plane} (hw : w ∈ H) (d : Plane) :
    fderiv ℝ (fderiv ℝ (fun v => log (lower v))) w d d ≤ 0 := by
  have he : (fun v => log (lower v)) =ᶠ[𝓝 w]
      (fun v => log (grav (axes v)) + log 2) := by
    filter_upwards [open_H.mem_nhds hw] with v hv
    rw [lower, log_mul (by norm_num : (2:ℝ) ≠ 0) (grav_pos integralLaws (axes_mem hv)).ne',
      add_comm]
  have hd : fderiv ℝ (fun v => log (lower v)) =ᶠ[𝓝 w]
      fderiv ℝ (fun v => log (grav (axes v))) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with v hv
    rw [hv, fderiv_add_const]
  rw [hd.fderiv_eq]
  exact log_curvature_imaginary hw d

private lemma local_contact {f g : Plane → ℝ} {w : Plane}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w)
    (hp : 0 < f w) (he : f w = g w)
    (hs : HasFDerivAt (fun y => f y - g y) (0 : Plane →L[ℝ] ℝ) w)
    (hc : positiveHessian (fun z => log (f z)) w)
    (hw : ∀ d : Plane, fderiv ℝ (fderiv ℝ (fun z => log (g z))) w d d ≤ 0) :
    positiveHessian (fun y => f y - g y) w := by
  intro d hd
  have hdiff : deriv (fun t : ℝ => f (w+t • d) - g (w+t • d)) 0 = 0 := by
    have h0 : DifferentiableAt ℝ (fun y => f y - g y) (w + (0:ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hs.differentiableAt
    simpa only [zero_smul, add_zero, hs.fderiv, zero_apply] using
      (h0.deriv_comp_add_smul (x := w) (y := d) (t := (0:ℝ)))
  have hft : ContDiffAt ℝ 2 f (w + (0:ℝ) • d) := by simpa
  have hgt : ContDiffAt ℝ 2 g (w + (0:ℝ) • d) := by simpa
  have hpt : 0 < f (w + (0:ℝ) • d) := by simpa
  have het : f (w + (0:ℝ) • d) = g (w + (0:ℝ) • d) := by simpa
  rw [← line_second_zero d (hf.sub hg)]
  apply (log_contact (line_smooth hft) (line_smooth hgt) hpt het hdiff ?_).2
  have hfl := hft.log hpt.ne'
  have hgl := hgt.log (hpt.trans_eq het).ne'
  rw [second_sub (line_smooth hfl) (line_smooth hgl), line_second hfl, line_second hgl,
    zero_smul, add_zero]
  exact sub_pos.mpr (lt_of_le_of_lt (hw d) (hc d hd))

theorem shape_hessian_imaginary {x : Plane} (hx : x ∈ D) :
    positiveHessian (energy (phi x).1 (phi x).2) x := by
  let A := (phi x).1
  let B := (phi x).2
  let h := -energy A B x
  have hs : stationary A B x := stationary_phi hx.1
  have hh : 0 < h := neg_pos.mpr (stationary_neg_aux hx.1 hs (grav_pos integralLaws hx.1)
    (grav_scale_lower integralLaws x hx.1))
  have hw := chart_mem hx.1
  have he : upper A B h (chart x) = lower (chart x) := by
    rw [← sub_eq_zero, shifted_eq hw, Function.comp_apply, axes_chart hx.1]
    exact add_neg_cancel _
  apply hessian_from_chart hx.1 (smooth_energy analysisLaws A B hx.1) hs
  apply shift_curvature (h := h) hw
  exact local_contact ((rot_smooth A B hw).add contDiffAt_const)
    (contDiffAt_const.mul ((grav_smooth (axes_mem hw)).comp _ (axes_smooth hw)))
    (add_pos (rot_pos hx.2.1 hx.2.2 hw) hh) he (critical_in_chart hx.1 hs h)
    (rot_curvature hx.2.1 hx.2.2 hh hw) (lower_curvature hw)

theorem regular_imaginary : Germs.regular := by
  intro x hx
  have ha := hx.1.1
  have hb := ha.trans hx.1.2
  have hd := sub_pos.mpr hx.1.2
  obtain ⟨hf, he⟩ := jacobian_at hx.1 (smooth_energy analysisLaws _ _ hx.1) (stationary_phi hx.1)
  refine ⟨hf, ?_⟩
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (detForm_pos (shape_hessian_imaginary hx))

/-- A global count using holomorphic duplication, a fourth-power chart and continuation. -/
theorem count_via_complex_analysis : BijOn phi D parameters :=
  Germs.count_by_continuation regular_imaginary

end Ellipsoid.CMean

#print axioms Ellipsoid.CMean.shape_hessian_imaginary
#print axioms Ellipsoid.CMean.regular_imaginary
#print axioms Ellipsoid.CMean.count_via_complex_analysis

end

/-! ## LiteralEquations -/

/-!
Independent check of the two equations as printed in Question 10.
In particular the same radical occurs in both, with the plus sign at b.
-/
noncomputable section
open Set MeasureTheory Filter Topology

namespace Ellipsoid

def article7 (a b x : ℝ) :=
  let c := (a*b)⁻¹
  ∫ t in Ioi (0:ℝ), (x^2-c^2)*t /
    (x * Real.sqrt ((a^2+t)*(b^2+t)*(c^2+t)) * (x^2+t) * (c^2+t))

lemma article7_left {a : ℝ} (ha : 0 < a) (b : ℝ) : article7 a b a = force a b := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [partialDensity_identity ha (mem_Ioi.mp ht)]
  simp only [density,kernel,add_comm t,div_eq_mul_inv,mul_inv_rev]
  ring

lemma article7_right {b : ℝ} (hb : 0 < b) (a : ℝ) : article7 a b b = force b a := by
  rw [← article7_left hb]
  simp only [article7,mul_comm a b,mul_comm (a^2+_) (b^2+_)]

def equations (A B : ℝ) (x : Plane) : Prop :=
  B/(x.2+x.1)^3 + A/(x.2-x.1)^3 = article7 x.1 x.2 x.2 ∧
  B/(x.2+x.1)^3 - A/(x.2-x.1)^3 = article7 x.1 x.2 x.1

lemma article7_stationary (A B : ℝ) {x : Plane} (hx : x ∈ U) :
    equations A B x ↔ stationary A B x := by
  have he := (smooth_energy analysisLaws A B hx).differentiableAt (by norm_num)
  have hs : stationary A B x ↔ fderiv ℝ (energy A B) x = 0 :=
    ⟨fun h => h.fderiv, fun h => by unfold stationary; rw [← h]; exact he.hasFDerivAt⟩
  rw [equations, article7_right (hx.1.trans hx.2),article7_left hx.1,hs,
    clm_eq_zero,(gradient hx he).1,(gradient hx he).2]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem all_orderings :
    (∃ x ∈ D, (x.1*x.2)⁻¹ < x.1) ∧ (∃ x ∈ D, (x.1*x.2)⁻¹ = x.1) ∧
    (∃ x ∈ D, x.1 < (x.1*x.2)⁻¹ ∧ (x.1*x.2)⁻¹ < x.2) := by
  have he := Germs.equal_axis_anchor
  have hs : 0 < (phi (1/2,4)).2 := by
    have ha : 0 < (1/2:ℝ) := by norm_num
    have hb : 0 < (4:ℝ) := by norm_num
    have hf : 0 < force 4 (1/2) :=
      (force_sign hb ha (z := 1/2) (by norm_num)).1.mpr (by norm_num)
    have hz : force (1/2) 4 = 0 := by
      rw [force_radial ha (z := 1/2) (by norm_num),sub_self,zero_div,zero_mul]
    simp only [phi,hz,add_zero]
    norm_num
    positivity
  have hn : ∀ᶠ a : ℝ in 𝓝 (1/2), (a,4) ∈ D := by
    have hc : ContinuousAt (fun a : ℝ => (a,(4:ℝ))) (1/2) := by fun_prop
    have hp := (Germs.phi_smooth he.1.1 (he.1.1.trans he.1.2)).continuousAt.comp
      (f := fun a : ℝ => (a,(4:ℝ))) (x := (1/2:ℝ)) hc
    filter_upwards [hc.eventually (open_U.eventually_mem he.1),
      hp.fst.eventually (lt_mem_nhds he.2.1),hp.snd.eventually (lt_mem_nhds hs)] with a ha h1 h2
    exact ⟨ha,h1,h2.le⟩
  obtain ⟨a,ha,ha'⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s := Ioi (1/2)))).and
    self_mem_nhdsWithin).exists
  have ha0 : 0 < a := ha.1.1
  have ha1 : 1/2 < a := ha'
  have hh : (a*4)⁻¹ < a := by
    rw [← one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨x,hx,hq⟩ := Germs.real_continuation.2.2
    (show ((1,0) : Plane) ∈ parameters by norm_num [parameters])
  exact ⟨⟨(a,4),ha,hh⟩,⟨(1/2,4),he,by norm_num⟩,
    ⟨x,hx,Germs.B_zero_order hx (congrArg Prod.snd hq)⟩⟩

end Ellipsoid

theorem riemann_article_7_equations (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃! x : ℝ × ℝ,
      let a := x.1
      let b := x.2
      let c := (a*b)⁻¹
      let P := fun v : ℝ => ∫ t in Ioi (0:ℝ),
        (v^2-c^2)*t / (v * Real.sqrt ((a^2+t)*(b^2+t)*(c^2+t)) * (v^2+t) * (c^2+t))
      (0 < a ∧ a < b) ∧
        B/(b+a)^3 + A/(b-a)^3 = P b ∧ B/(b+a)^3 - A/(b-a)^3 = P a := by
  change ∃! x, x ∈ Ellipsoid.U ∧ Ellipsoid.equations A B x
  obtain ⟨x,⟨hx,hs⟩,hu⟩ := (Ellipsoid.riemann hA hB).1
  refine ⟨x,⟨hx,(Ellipsoid.article7_stationary A B hx).mpr hs⟩,?_⟩
  rintro y ⟨hy,he⟩
  exact hu y ⟨hy,(Ellipsoid.article7_stationary A B hy).mp he⟩

#print axioms riemann_article_7_equations
#print axioms Ellipsoid.all_orderings

end

/-! ## Monodromy -/

/-!
On a small circle of ray parameters the ordered germ lifts continuously.
A full turn in the parameter sends the distinguished root to i times itself.
After two turns the lift is still distinct and after four it closes.
-/
noncomputable section
open Filter Set Topology
namespace Ellipsoid.Germs

def loopRoot (r t : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (↑(Real.pi / 2 * t) * Complex.I)

def loopBase (r t : ℝ) : ℂ :=
  (r : ℂ)^4 * Complex.exp (↑(2 * Real.pi * t) * Complex.I)

lemma loop_power (r t : ℝ) : loopRoot r t ^ 4 = loopBase r t := by
  rw [loopRoot, loopBase, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma loop_shift (r t : ℝ) : loopRoot r (t+1) = Complex.I * loopRoot r t := by
  have h : (↑(Real.pi/2*(t+1)) : ℂ)*Complex.I =
      ↑(Real.pi/2*t)*Complex.I + Real.pi/2*Complex.I := by
    push_cast
    ring
  rw [loopRoot, loopRoot, h, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ring

lemma loop_half (r t : ℝ) : loopRoot r (t+2) = -loopRoot r t := by
  rw [show t+2=t+1+1 by ring, loop_shift, loop_shift, ← mul_assoc,
    ← sq, Complex.I_sq, neg_one_mul]

lemma loop_close (r t : ℝ) : loopRoot r (t+4) = loopRoot r t := by
  rw [show t+4=t+2+2 by ring,loop_half,loop_half,neg_neg]

lemma loop_abs {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖loopRoot r t‖ = r := by
  rw [loopRoot,norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.norm_exp_ofReal_mul_I,mul_one]

/-- The circuit in Figure 1 lifts all the way around the local four-sheeted cover. -/
theorem four_turn_lift {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∃ L : ℝ → Axes, Continuous L ∧
      L 0 = realPair (ordered (ray A B (r^4))) ∧
      ∀ t : ℝ, cPhi (L t) = cRay A B (loopBase r t) ∧
        (normal (L t)).1 = loopRoot r t * fourthRoot A ∧
        (normal (L (t+1))).1 = Complex.I * (normal (L t)).1 ∧
        L (t+1) ≠ L t ∧ L (t+2) ≠ L t ∧ L (t+4) = L t := by
  obtain ⟨g,hg,_,hgerm,hreal⟩ := ramified_series hA hB
  obtain ⟨ε,he,h⟩ := Metric.eventually_nhds_iff.mp (hgerm.and hg.eventually_analyticAt)
  have ha : fourthRoot A ≠ 0 := by
    intro hz
    have h4 := fourthRoot_pow (A : ℂ)
    rw [hz,zero_pow (by decide : 4 ≠ (0:ℕ))] at h4
    exact Complex.ofReal_ne_zero.mpr hA.ne' h4.symm
  filter_upwards [self_mem_nhdsWithin, hreal, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds he)] with r hr hr' hrε
  have hp : 0 < r := hr
  have hd (t : ℝ) : dist (loopRoot r t) 0 < ε := by
    rw [dist_zero_right,loop_abs hp]
    exact hrε
  have H (t : ℝ) : (normal (g (loopRoot r t))).1 = loopRoot r t * fourthRoot A :=
    congrArg Prod.fst (h (hd t)).1.1
  have hc : Continuous (loopRoot r) := by unfold loopRoot; fun_prop
  refine ⟨g ∘ loopRoot r,continuous_iff_continuousAt.mpr (fun t =>
    (h (hd t)).2.continuousAt.comp hc.continuousAt),?_,?_⟩
  · simpa [Function.comp_apply,loopRoot] using hr'
  intro t
  refine ⟨?_,H t,?_,?_,?_,?_⟩
  · rw [← loop_power]
    exact (h (hd t)).1.2
  · rw [Function.comp_apply, Function.comp_apply,H,H,loop_shift, mul_assoc]
  · intro ht
    have hk := congrArg (fun p => (normal p).1) ht
    simp only [Function.comp_apply,H] at hk
    rw [loop_shift] at hk
    have hz : loopRoot r t ≠ 0 := by rw [← norm_pos_iff,loop_abs hp]; exact hp
    have hi := mul_right_cancel₀ hz ((mul_right_cancel₀ ha hk).trans (one_mul _).symm)
    have hr := congrArg Complex.im hi
    norm_num at hr
  · intro ht
    have hk := congrArg (fun p => (normal p).1) ht
    simp only [Function.comp_apply,H] at hk
    rw [loop_half] at hk
    have hz : loopRoot r t ≠ 0 := by rw [← norm_pos_iff,loop_abs hp]; exact hp
    have heq := mul_right_cancel₀ ha hk
    exact hz (by linear_combination -heq/2)
  · simp only [Function.comp_apply,loop_close]

end Ellipsoid.Germs

#print axioms Ellipsoid.Germs.four_turn_lift

end

/-! ## Dimensional -/

/-!
Riemann's original scaling and the two possible orders of the equatorial
axes. The parameter g here is the product ε π and the volume is ρ³.
-/
noncomputable section
open Filter Set Topology MeasureTheory
namespace Ellipsoid

def conclusion (V : Set Plane) (f : Plane → ℝ) : Prop :=
  (∃! x, x ∈ V ∧ HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x) ∧
  ∀ x ∈ V, ContDiffAt ℝ 2 f x ∧
    (HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x → f x < 0 ∧ positiveHessian f x ∧
      ∀ y ∈ V, y ≠ x → f x < f y)

private lemma conclusion.transfer {V W : Set Plane} {f g : Plane → ℝ}
    (hf : conclusion V f) (L : Plane ≃L[ℝ] Plane) (hw : IsOpen W)
    (hmem : ∀ x, x ∈ W ↔ L x ∈ V)
    {k : ℝ} (hk : 0 < k) (heq : ∀ x ∈ W, g x = k * f (L x)) :
    conclusion W g := by
  have he (x : Plane) (hx : x ∈ W) : g =ᶠ[𝓝 x] k • (f ∘ L) := by
    filter_upwards [hw.mem_nhds hx] with y hy
    exact heq y hy
  have hl (x : Plane) : HasFDerivAt L (L : Plane →L[ℝ] Plane) x := L.hasFDerivAt
  have stat (x : Plane) (hx : x ∈ W) : HasFDerivAt g (0 : Plane →L[ℝ] ℝ) x ↔
      HasFDerivAt f (0 : Plane →L[ℝ] ℝ) (L x) := by
    have hs := ((hf.2 _ ((hmem x).mp hx)).1.differentiableAt (by norm_num)).hasFDerivAt
    have ht := (((hs.comp x (hl x)).const_smul k).congr_of_eventuallyEq (he x hx))
    constructor
    · intro hg
      have hz := (smul_eq_zero.mp (ht.unique hg)).resolve_left hk.ne'
      have h0 : fderiv ℝ f (L x) = 0 := by
        apply ContinuousLinearMap.ext
        intro d
        simpa using DFunLike.congr_fun hz (L.symm d)
      rwa [h0] at hs
    · intro h
      simpa using ((h.comp x (hl x)).const_smul k).congr_of_eventuallyEq (he x hx)
  constructor
  · obtain ⟨y,⟨hy,hc⟩,hu⟩ := hf.1
    have hx := (hmem (L.symm y)).mpr (by simpa)
    refine ⟨L.symm y,⟨hx,(stat _ hx).mpr (by simpa)⟩,?_⟩
    rintro x ⟨hx',hs⟩
    apply L.injective
    rw [L.apply_symm_apply]
    exact hu _ ⟨(hmem _).mp hx',(stat _ hx').mp hs⟩
  intro x hx
  have hy := (hmem _).mp hx
  have hs := (hf.2 _ hy).1
  have hL : ContDiffAt ℝ 2 L x := L.contDiff.contDiffAt
  have hsm : ContDiffAt ℝ 2 (k • (f ∘ L)) x := (hs.comp x hL).const_smul k
  refine ⟨hsm.congr_of_eventuallyEq (he x hx),fun hg => ?_⟩
  have hc := (stat x hx).mp hg
  obtain ⟨hn,hp,hm⟩ := (hf.2 _ hy).2 hc
  refine ⟨by rw [heq x hx]; exact mul_neg_of_pos_of_neg hk hn,?_,?_⟩
  · intro d hd
    have hne : L d ≠ 0 := L.map_ne_zero_iff.mpr hd
    have hz : fderiv ℝ (k • fderiv ℝ (f ∘ L)) = k • fderiv ℝ (fderiv ℝ (f ∘ L)) :=
      fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ (f ∘ L)) k
    rw [((he x hx).fderiv (𝕜 := ℝ)).fderiv_eq, fderiv_const_smul_field,hz]
    change 0 < k * fderiv ℝ (fderiv ℝ (f ∘ L)) x d d
    rw [second_comp_critical hs hL hc,(hl x).fderiv]
    exact mul_pos hk (hp _ hne)
  · intro z hz hn
    rw [heq x hx,heq z hz]
    exact mul_lt_mul_of_pos_left (hm _ ((hmem _).mp hz) (L.injective.ne hn)) hk

def physical (ρ g A B : ℝ) (x : Plane) :=
  kin A B x - 2*g*ρ^3*R (x.1^2) (x.2^2) ((ρ^3/(x.1*x.2))^2)

lemma physical_scale {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g)
    (A B : ℝ) {x : Plane} (hx : x ∈ U) :
    physical ρ g A B (ρ • x) = g*ρ^2 *
      energy (A/(g*ρ^4)) (B/(g*ρ^4)) x := by
  have ha := hx.1
  have hb := ha.trans hx.2
  have hp := mul_pos ha hb
  have hd := sub_pos.mpr hx.2
  have his : ρ^3 / (ρ*x.1*(ρ*x.2)) = ρ*(x.1*x.2)⁻¹ := by
    field_simp
  have hR := R_scale (x := x.1^2) (y := x.2^2) (z := ((x.1*x.2)⁻¹)^2)
    (by positivity) (by positivity) (by positivity) hρ
  simp only [physical,energy,kin,grav,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,his,
    mul_pow,hR,← mul_sub,← mul_add]
  field_simp

theorem dimensional {ρ g A B : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hA : 0 < A) (hB : 0 ≤ B) :
    conclusion U (physical ρ g A B) := by
  let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.smulLeft (Units.mk0 ρ⁻¹ (by positivity))
  have hL (x : Plane) : L x = ρ⁻¹ • x := rfl
  have hm (x : Plane) : x ∈ U ↔ L x ∈ U := by
    have hi := inv_pos.mpr hρ
    simp only [hL,U,Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      mul_pos_iff_of_pos_left hi,mul_lt_mul_iff_right₀ hi]
  have h : conclusion U (energy (A/(g*ρ^4)) (B/(g*ρ^4))) :=
    riemann (div_pos hA (by positivity)) (div_nonneg hB (by positivity))
  apply h.transfer L open_U hm (k := g*ρ^2) (by positivity)
  intro x hx
  have he := physical_scale hρ hg A B ((hm x).mp hx)
  rw [show ρ • L x = x from (hL x ▸ smul_inv_smul₀ hρ.ne' x)] at he
  exact he

def opposite : Set Plane := {x | 0 < x.2 ∧ x.2 < x.1}

lemma physical_swap (ρ g A B : ℝ) (x : Plane) :
    physical ρ g A B x = physical ρ g A B x.swap := by
  simp only [physical,kin,Prod.fst_swap,Prod.snd_swap,mul_comm x.2 x.1,add_comm x.1 x.2,
    show (x.1-x.2)^2 = (x.2-x.1)^2 by ring]
  unfold R kernel
  rw [show (fun t : ℝ => 1 / Real.sqrt ((t+x.2^2)*(t+x.1^2)*(t+(ρ^3/(x.1*x.2))^2))) =
      (fun t : ℝ => 1 / Real.sqrt ((t+x.1^2)*(t+x.2^2)*(t+(ρ^3/(x.1*x.2))^2))) by
    funext t
    rw [mul_comm (t+x.2^2) (t+x.1^2)]]

/-- The original two ordered chambers, with arbitrary prescribed volume and strength. -/
theorem both_chambers {ρ g A B : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hA : 0 < A) (hB : 0 ≤ B) :
    conclusion U (physical ρ g A B) ∧ conclusion opposite (physical ρ g A B) := by
  have h := dimensional hρ hg hA hB
  have ho : IsOpen opposite :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  refine ⟨h,h.transfer (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) ho (fun _ => Iff.rfl) one_pos ?_⟩
  intro x _
  rw [one_mul]
  exact physical_swap ρ g A B x

/-- The central potential in the original convention with dimensionless Δ. -/
def centralH (a b c : ℝ) :=
  Real.pi * ∫ t in Ioi (0:ℝ),
    1 / Real.sqrt ((1+t/a^2)*(1+t/b^2)*(1+t/c^2))

lemma centralH_formula {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    centralH a b c = Real.pi * (a*b*c) * R (a^2) (b^2) (c^2) := by
  rw [centralH, R, mul_assoc Real.pi (a*b*c), ← MeasureTheory.integral_const_mul (a*b*c)]
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : (1+t/a^2)*(1+t/b^2)*(1+t/c^2) =
      ((t+a^2)*(t+b^2)*(t+c^2))/(a*b*c)^2 := by
    field_simp
    ring
  dsimp only
  rw [h, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity), kernel, one_div,
    inv_div, mul_one_div]

def article9 (ρ ε A B : ℝ) (x : Plane) :=
  A/(x.1-x.2)^2 + B/(x.1+x.2)^2 - 2*ε*centralH x.1 x.2 (ρ^3/(x.1*x.2))

lemma article9_physical {ρ : ℝ} (hρ : 0 < ρ) (ε A B : ℝ) {x : Plane}
    (ha : 0 < x.1) (hb : 0 < x.2) :
    article9 ρ ε A B x = physical ρ (ε*Real.pi) A B x := by
  rw [article9, physical, kin, centralH_formula ha hb (by positivity),
    mul_div_cancel₀ _ (mul_pos ha hb).ne',add_comm x.1 x.2,
    show (x.1-x.2)^2 = (x.2-x.1)^2 by ring]
  ring

theorem article9_both {ρ ε A B : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hA : 0 < A) (hB : 0 ≤ B) :
    conclusion U (article9 ρ ε A B) ∧ conclusion opposite (article9 ρ ε A B) := by
  obtain ⟨h,h'⟩ := both_chambers hρ (mul_pos hε Real.pi_pos) hA hB
  have ho : IsOpen opposite :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  constructor
  · apply h.transfer (ContinuousLinearEquiv.refl ℝ Plane) open_U (fun _ => Iff.rfl) one_pos
    intro x hx
    rw [one_mul]
    exact article9_physical hρ ε A B hx.1 (hx.1.trans hx.2)
  · apply h'.transfer (ContinuousLinearEquiv.refl ℝ Plane) ho (fun _ => Iff.rfl) one_pos
    intro x hx
    rw [one_mul]
    exact article9_physical hρ ε A B (hx.1.trans hx.2) hx.1

end Ellipsoid

#print axioms Ellipsoid.centralH_formula
#print axioms Ellipsoid.article9_both
#print axioms Ellipsoid.physical_scale
#print axioms Ellipsoid.both_chambers

end

/-! ## TopologyCheck -/

/-!
The real parameter map is a homeomorphism in the relative topology.
This also gives path connectedness and compact preimages at B = 0.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

lemma ordered_phi {x : Plane} (hx : x ∈ D) : ordered (phi x) = x :=
  real_continuation.2.1 (solution hx.2).1 hx (solution hx.2).2

def parameter_homeomorphism : D ≃ₜ parameters where
  toFun x := ⟨phi x.val,x.property.2⟩
  invFun p := ⟨ordered p.val,(solution p.property).1⟩
  left_inv x := Subtype.ext (ordered_phi x.property)
  right_inv p := Subtype.ext (solution p.property).2
  continuous_toFun := by
    have hc : ContinuousOn phi D :=
      fun _ hx => (phi_smooth hx.1.1 (hx.1.1.trans hx.1.2)).continuousAt.continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp ordered_continuous).subtype_mk _

theorem global_homeomorphism :
    ∃ e : D ≃ₜ parameters, ∀ x : D, (e x).val = phi x.val :=
  ⟨parameter_homeomorphism,fun _ => rfl⟩

/-- At every target, including the edge, the inverse is the restriction
of a complex differentiable inverse on an ambient neighborhood. -/
theorem inverse_extension {q : Plane} (hq : q ∈ parameters) :
    ∃ j : Axes → Axes, ContDiffAt ℂ 1 j (realPair q) ∧
      (∀ᶠ z in 𝓝 (realPair q), cPhi (j z) = z) ∧
      ∀ᶠ p in 𝓝[parameters] q, j (realPair p) = realPair (ordered p) := by
  obtain ⟨hd,he⟩ := solution hq
  obtain ⟨_,j,hj,hl,hr⟩ := complex_inverse hd
  rw [real_cPhi,he] at hj hr
  refine ⟨j,hj,hr,?_⟩
  have hu := realPair_cont.continuousAt.tendsto.comp (ordered_continuous _ hq).tendsto
  filter_upwards [hu.eventually hl,self_mem_nhdsWithin] with p hp hq'
  simpa only [Function.comp_apply, real_cPhi,(solution hq').2] using hp

theorem preimage_via_ordered {K : Set Plane} (hk : K ⊆ parameters) :
    {x | x ∈ D ∧ phi x ∈ K} = ordered '' K := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨phi x,he,ordered_phi hx⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(solution (hk hq)).1, (solution (hk hq)).2.symm ▸ hq⟩

theorem compact_preimages {K : Set Plane} (hk : K ⊆ parameters) (hc : IsCompact K) :
    IsCompact {x | x ∈ D ∧ phi x ∈ K} := by
  rw [preimage_via_ordered hk]
  exact hc.image_of_continuousOn (ordered_continuous.mono hk)

theorem connected_domain : IsPathConnected D := by
  have hv : Convex ℝ parameters := (convex_Ioi (0:ℝ)).prod (convex_Ici (0:ℝ))
  have hn : parameters.Nonempty := ⟨_,equal_axis_anchor.2⟩
  have h := (hv.isPathConnected hn).image' ordered_continuous
  rw [← preimage_via_ordered (Subset.rfl : parameters ⊆ parameters)] at h
  have he : {x | x ∈ D ∧ phi x ∈ parameters} = D :=
    Set.ext fun _ => ⟨And.left,fun hx => ⟨hx,hx.2⟩⟩
  rwa [he] at h

end Ellipsoid.Germs

#print axioms Ellipsoid.Germs.global_homeomorphism
#print axioms Ellipsoid.Germs.inverse_extension
#print axioms Ellipsoid.Germs.compact_preimages
#print axioms Ellipsoid.Germs.connected_domain

end

/-! ## SphereBounds -/

/-! The spherical normalization, strict comparison and global concavity. -/
noncomputable section
open Real Set Filter MeasureTheory Topology
namespace Ellipsoid

theorem sphere_value : R 1 1 1 = 2 := by
  let f : ℝ → ℝ := fun t => t+1
  have hf : MonotoneOn f (Ioi 0) := fun _ _ _ _ h => add_le_add_left h 1
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt f 1 (Ioi 0) t :=
    fun t _ => ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt
  have him : f '' Ioi 0 = Ioi 1 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mem_Ioi.mpr (lt_add_of_pos_left 1 (mem_Ioi.mp ht))
    · intro hu
      exact ⟨u-1, mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hu)), sub_add_cancel u 1⟩
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn (f' := fun _ => 1)
    measurableSet_Ioi hd hf (fun t : ℝ => t^(-(1+1/2:ℝ)))
  rw [him, integral_Ioi_rpow_of_lt (by norm_num : -(1+1/2:ℝ) < -1) one_pos,
    one_rpow] at h
  calc
    _ = ∫ t in Ioi (0:ℝ), (t+1)^(-(1+1/2:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hp : 0 < t+1 := by have := mem_Ioi.mp ht; positivity
      dsimp only
      rw [kernel, Real.sqrt_mul (mul_pos hp hp).le, Real.sqrt_mul hp.le, ← sq,
        Real.sq_sqrt hp.le, Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one,
        ← Real.sqrt_eq_rpow, one_div]
    _ = 2 := by
      simp only [one_smul, f] at h
      rw [← h]
      norm_num

private lemma am_two (u : ℝ) (hu : 0 < u) : 3 ≤ 2*u+(u⁻¹)^2 := by
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ 2*u+1 by positivity)]

private lemma sphere_strict {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    kernel (a^2) (b^2) (((a*b)⁻¹)^2) t < kernel 1 1 1 t := by
  have hb := ha.trans hab
  have hp : 0 < a*b := mul_pos ha hb
  have hc : 0 < (a*b)⁻¹ := inv_pos.mpr hp
  have h0 : (a*b)^2*((a*b)⁻¹)^2 = 1 := by field_simp
  have hi : (a*b)*((a*b)⁻¹)^2 = (a*b)⁻¹ := by field_simp
  have h1 : 3 < a^2+b^2+((a*b)⁻¹)^2 := by
    nlinarith only [am_two _ hp, sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne)]
  have h2 : 3 < (a*b)^2+((a*b)⁻¹)^2*(a^2+b^2) := by
    have h := am_two _ hc
    rw [inv_inv] at h
    nlinarith only [h,hi,mul_pos (pow_pos hc 2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne))]
  unfold kernel
  apply one_div_lt_one_div_of_lt (by positivity)
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith only [h0, mul_pos (sub_pos.mpr h1) (pow_pos ht 2),mul_pos (sub_pos.mpr h2) ht]

theorem gravity_below_sphere {x : Plane} (hx : x ∈ U) : grav x < 2 := by
  have ha := hx.1
  have hb := ha.trans hx.2
  let g := kernel (x.1^2) (x.2^2) (((x.1*x.2)⁻¹)^2)
  have hi : IntegrableOn g (Ioi 0) := kernel_integrable (by positivity) (by positivity)
    (by positivity)
  have hs := kernel_integrable one_pos one_pos one_pos
  have hpos : ∀ t ∈ Ioi 0, 0 < (kernel 1 1 1 - g) t :=
    fun _ ht => sub_pos.mpr (sphere_strict ha hx.2 (mem_Ioi.mp ht))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (kernel 1 1 1 - g) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos t ht).le
  have h : 0 < ∫ t in Ioi (0:ℝ), (kernel 1 1 1 - g) t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae hn (hs.sub hi)).mpr ?_
    have hsub : Ioi 0 ⊆ Function.support (kernel 1 1 1 - g) :=
      fun t ht => (hpos t ht).ne'
    rw [inter_eq_self_of_subset_right hsub]
    exact isOpen_Ioi.measure_pos volume nonempty_Ioi
  simp only [Pi.sub_apply] at h
  rw [integral_sub hs hi] at h
  rw [← sphere_value]
  exact sub_pos.mp h

theorem gap_at_stationary {A B : ℝ} (hB : 0 ≤ B) {x : Plane} (hx : x ∈ U)
    (hs : stationary A B x) : A/2 < (x.2-x.1)^2 := by
  have hd := sub_pos.mpr hx.2
  have hk : A/(x.2-x.1)^2 ≤ kin A B x := le_add_of_nonneg_right (by positivity)
  obtain ⟨he,hj⟩ := virial hx hs
  have h : A/(x.2-x.1)^2 < 2 := by linarith only [hk, he, hj, gravity_below_sphere hx]
  linarith only [(div_lt_iff₀ (pow_pos hd 2)).mp h]

theorem concave_log_gravity : ConcaveOn ℝ H (fun v => log (grav (axes v))) := by
  refine ⟨convex_H, ?_⟩
  intro x hx y hy a b ha hb hab
  let g := fun v : Plane => log (grav (axes v))
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • (y-x) ∈ H := by
    have h := convex_H hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [show x + t • (y-x) = (1-t) • x + t • y by module]
    exact h
  have smooth (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 2 g (x + t • (y-x)) := by
    have hw := mem t ht
    exact ((grav_smooth (axes_mem hw)).comp _ (axes_smooth hw)).log
      (grav_pos integralLaws (axes_mem hw)).ne'
  have sc : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun t : ℝ => g (x + t • (y-x))) := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc 0 1)
    · exact fun t ht => ((line_smooth (smooth t ht)).differentiableAt
        (by norm_num)).differentiableWithinAt
    · exact fun t ht => (diff_deriv (line_smooth (smooth t ht))).differentiableWithinAt
    · intro t ht
      exact (line_second (smooth t ht)).trans_le (CMean.log_curvature_imaginary (mem t ht) _)
  have e : x + b • (y-x) = a • x + b • y := by
    rw [show a = 1-b from by linarith]
    module
  have h := sc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_smul,one_smul,add_zero,zero_add,
    add_sub_cancel,add_sub_cancel_left,e,g] using h

end Ellipsoid

#print axioms Ellipsoid.sphere_value
#print axioms Ellipsoid.gravity_below_sphere
#print axioms Ellipsoid.gap_at_stationary
#print axioms Ellipsoid.concave_log_gravity

end

/-! ## GlobalRay -/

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
    rw [dif_pos h]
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

end
