module

public import Ellipsoids.Shapes

@[expose] public section

/-! Scalar second derivatives along straight lines and at contact of two levels. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

lemma line_smooth {f : Plane → ℝ} {x d : Plane} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (x + t • d)) :
    ContDiffAt ℝ 2 (fun s : ℝ => f (x + s • d)) t :=
  hf.comp t (f := fun s : ℝ => x + s • d) (by fun_prop)

set_option maxHeartbeats 600000 in
lemma line_second {f : Plane → ℝ} {x d : Plane} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (x + t • d)) :
    deriv (deriv (fun s : ℝ => f (x + s • d))) t =
      fderiv ℝ (fderiv ℝ f) (x + t • d) d d := by
  have he : deriv (fun s : ℝ => f (x + s • d)) =ᶠ[𝓝 t]
      (fun s : ℝ => fderiv ℝ f (x + s • d) d) := by
    have hcont : ContinuousAt (fun s : ℝ => x + s • d) t := by fun_prop
    filter_upwards [hcont.eventually (hf.eventually (by simp))] with s hs
    exact (hs.differentiableAt (by norm_num)).deriv_comp_add_smul
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (x + t • d) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa only [zero_add, one_smul] using (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).smul_const d)
  have h2 := (hfd.hasFDerivAt.comp_hasDerivAt t hl).clm_apply (hasDerivAt_const t d)
  rw [he.deriv_eq]
  simpa only [Function.comp_apply, map_zero, add_zero] using h2.deriv

lemma line_second_zero {f : Plane → ℝ} {x : Plane} (d : Plane)
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun s : ℝ => f (x + s • d))) 0 = fderiv ℝ (fderiv ℝ f) x d d := by
  have h0 : ContDiffAt ℝ 2 f (x + (0:ℝ) • d) := by simpa
  simpa only [zero_smul, add_zero] using line_second h0

lemma diff_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt_one

lemma second_sub {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun t => f t - g t)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have he : deriv (fun t => f t - g t) =ᶠ[𝓝 x] (fun t => deriv f t - deriv g t) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with t ht hu
    exact deriv_fun_sub (ht.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))
  rw [he.deriv_eq, deriv_fun_sub (diff_deriv hf) (diff_deriv hg)]

lemma second_log {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (hp : 0 < f x) :
    deriv (deriv (fun t => log (f t))) x =
    (deriv (deriv f) x * f x - deriv f x * deriv f x) / f x ^ 2 := by
  have he : deriv (fun t => log (f t)) =ᶠ[𝓝 x] (fun t => deriv f t / f t) := by
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually_ne hp.ne'] with t ht hu
    exact ((ht.differentiableAt (by norm_num)).hasDerivAt.log hu).deriv
  rw [he.deriv_eq]
  exact ((diff_deriv hf).hasDerivAt.fun_div
    (hf.differentiableAt (by norm_num)).hasDerivAt hp.ne').deriv

/-- Curvature transfers from the logarithmic ratio at a stationary contact. -/
lemma log_contact {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hp : 0 < f 0) (he : f 0 = g 0) (hs : deriv (fun t => f t - g t) 0 = 0)
    (hc : 0 < deriv (deriv (fun t => log (f t) - log (g t))) 0) :
    deriv (fun t => log (f t) - log (g t)) 0 = 0 ∧
      0 < deriv (deriv (fun t => f t - g t)) 0 := by
  have hq := hp.trans_eq he
  have hf' := hf.differentiableAt (by norm_num)
  have hg' := hg.differentiableAt (by norm_num)
  rw [deriv_fun_sub hf' hg', sub_eq_zero] at hs
  constructor
  · rw [deriv_fun_sub (hf'.log hp.ne') (hg'.log hq.ne'),
      (hf'.hasDerivAt.log hp.ne').deriv, (hg'.hasDerivAt.log hq.ne').deriv, he, hs, sub_self]
  · rw [second_sub (hf.log hp.ne') (hg.log hq.ne'), second_log hf hp, second_log hg hq,
      hs, he, ← sub_div] at hc
    have hn := (div_pos_iff_of_pos_right (pow_pos hq 2)).mp hc
    rw [second_sub hf hg]
    apply pos_of_mul_pos_left _ hq.le
    nlinarith only [hn]

/-- A midpoint bound on a neighborhood controls the second derivative. -/
lemma second_nonpos_of_mid {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f (-t) + f t ≤ 2 * f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! h
  have hc : ContinuousAt (deriv (deriv f)) 0 :=
    ((hf.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  have hev := ((hf.eventually (by simp)).and (hc.eventually (lt_mem_nhds h))).and hm
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp hev
  have near (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      (ContDiffAt ℝ 2 f t ∧ 0 < deriv (deriv f) t) ∧ f (-t) + f t ≤ 2*f 0 := by
    apply hnear
    rwa [Real.dist_eq, sub_zero, abs_lt]
  have hsc : StrictConvexOn ℝ (Ioo (-ε) ε) f := by
    apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    · exact fun t ht => (near t ht).1.1.continuousAt.continuousWithinAt
    · exact fun t ht => (near t ht).1.2
  have hl : -(ε/2) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hr : ε/2 ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hmid := hsc.2 hl hr (by linarith) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul, show (1/2:ℝ)*(-(ε/2)) + 1/2*(ε/2) = 0 by ring] at hmid
  linarith only [hmid, (near _ hr).2]

lemma rise_on_unit {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f t)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, 0 < deriv (deriv f) t)
    (h0 : deriv f 0 = 0) : f 0 < f 1 := by
  have hsc : StrictConvexOn ℝ (Icc (0:ℝ) 1) f :=
    strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) h2
  have hl : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hr : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hs := hsc.deriv_lt_slope hl hr zero_lt_one ((hf 0 hl).differentiableAt (by norm_num))
  simpa only [slope_def_field, sub_zero, div_one, h0, sub_pos] using hs

end Ellipsoid
