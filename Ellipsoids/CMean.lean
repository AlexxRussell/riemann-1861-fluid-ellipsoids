module

public import Ellipsoids.DuplicationLimit

@[expose] public section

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
