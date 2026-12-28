module

public import Ellipsoids.CMean
public import Ellipsoids.FreeAxes

@[expose] public section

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
