module

public import Ellipsoids.LineCalculus
public import Ellipsoids.Coordinates

@[expose] public section

/-!
Comparison at a negative energy level. The conclusion includes the actual
second derivative at the contact, not only the strict minimum property.
-/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

structure Level (f g : Plane → ℝ) : Prop where
  sf : ∀ w ∈ H, ContDiffAt ℝ 2 f w
  sg : ∀ w ∈ H, ContDiffAt ℝ 2 g w
  pf : ∀ w ∈ H, 0 < f w
  pg : ∀ w ∈ H, 0 < g w
  bend : ∀ w ∈ H, positiveHessian (fun z => log (f z)) w
  mid : ∀ w ∈ H, ∀ d : Plane, ∀ t : ℝ, w + (-t) • d ∈ H → w + t • d ∈ H →
    log (g (w + (-t) • d)) + log (g (w + t • d)) ≤ 2 * log (g w)

def test (f g : Plane → ℝ) (w : Plane) := log (f w) - log (g w)

namespace Level
variable {f g : Plane → ℝ} (L : Level f g)
include L

lemma smooth {w : Plane} (hw : w ∈ H) : ContDiffAt ℝ 2 (test f g) w :=
  ((L.sf w hw).log (L.pf w hw).ne').sub ((L.sg w hw).log (L.pg w hw).ne')

lemma weak {w : Plane} (hw : w ∈ H) (d : Plane) :
    fderiv ℝ (fderiv ℝ (fun z => log (g z))) w d d ≤ 0 := by
  have hs := (L.sg w hw).log (L.pg w hw).ne'
  rw [← line_second_zero d hs]
  apply second_nonpos_of_mid
  · apply line_smooth (f := fun z => log (g z)) (x := w) (d := d)
    simpa only [zero_smul, add_zero]
  · have ha : ContinuousAt (fun t : ℝ => w + (-t) • d) 0 := by fun_prop
    have hb : ContinuousAt (fun t : ℝ => w + t • d) 0 := by fun_prop
    have hl : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w + (-t) • d ∈ H :=
      ha.eventually (open_H.eventually_mem (by simpa))
    have hr : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w + t • d ∈ H :=
      hb.eventually (open_H.eventually_mem (by simpa))
    filter_upwards [hl,hr] with t ht hu
    simpa only [zero_smul, add_zero] using L.mid w hw d t ht hu

lemma strict {x d : Plane} {t : ℝ} (ht : x + t • d ∈ H) (hd : d ≠ 0) :
    0 < deriv (deriv (fun s : ℝ => test f g (x + s • d))) t := by
  have hf := (L.sf _ ht).log (L.pf _ ht).ne'
  have hg := (L.sg _ ht).log (L.pg _ ht).ne'
  unfold test
  rw [second_sub (line_smooth hf) (line_smooth hg), line_second hf, line_second hg]
  exact sub_pos.mpr (lt_of_le_of_lt (L.weak ht d) (L.bend _ ht d hd))

lemma contact {x : Plane} (hx : x ∈ H) (he : f x = g x)
    (hs : HasFDerivAt (fun y => f y - g y) (0 : Plane →L[ℝ] ℝ) x)
    {d : Plane} (hd : d ≠ 0) :
    deriv (fun t : ℝ => test f g (x + t • d)) 0 = 0 ∧
      0 < fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x d d := by
  have ht : x + (0:ℝ) • d ∈ H := by simpa
  have hdiff : deriv (fun t : ℝ => f (x+t • d) - g (x+t • d)) 0 = 0 := by
    have h0 : DifferentiableAt ℝ (fun y => f y - g y) (x + (0:ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hs.differentiableAt
    simpa only [zero_smul, add_zero, hs.fderiv, zero_apply] using
      (h0.deriv_comp_add_smul (x := x) (y := d) (t := (0:ℝ)))
  rw [← line_second_zero d ((L.sf x hx).sub (L.sg x hx))]
  exact log_contact (line_smooth (L.sf _ ht)) (line_smooth (L.sg _ ht))
    (L.pf _ ht) (by simpa) hdiff (L.strict ht hd)

theorem compare {x : Plane} (hx : x ∈ H) (he : f x = g x)
    (hs : HasFDerivAt (fun y => f y - g y) (0 : Plane →L[ℝ] ℝ) x) :
    positiveHessian (fun y => f y - g y) x ∧ ∀ y ∈ H, y ≠ x → g y < f y := by
  refine ⟨fun _ hd => (L.contact hx he hs hd).2, ?_⟩
  intro y hy hne
  have hd : y-x ≠ 0 := sub_ne_zero.mpr hne
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • (y-x) ∈ H := by
    have h := convex_H hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [show x + t • (y-x) = (1-t) • x + t • y by module]
    exact h
  have hr := rise_on_unit (f := fun t : ℝ => test f g (x + t • (y-x)))
    (fun t ht => line_smooth (L.smooth (mem t ht)))
    (fun t ht => L.strict (mem t ht) hd)
    (L.contact hx he hs hd).1
  have hp : log (g y) < log (f y) := by
    simpa only [zero_smul, one_smul, add_zero, add_sub_cancel, add_sub_cancel_left, test, he, sub_self,
      sub_pos] using hr
  exact (log_lt_log_iff (L.pg y hy) (L.pf y hy)).mp hp

end Level
end Ellipsoid
