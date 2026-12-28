module

public import Ellipsoids.MeanBound

@[expose] public section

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
