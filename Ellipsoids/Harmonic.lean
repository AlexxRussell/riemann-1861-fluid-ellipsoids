module

public import Ellipsoids.Imaginary
public import Ellipsoids.Smooth
public import Ellipsoids.LineCalculus

@[expose] public section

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
