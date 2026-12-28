module

public import Ellipsoids.ComplexForce
public import Ellipsoids.LocalInverse
public import Ellipsoids.JacobianCore

@[expose] public section

/-!
Complex continuation of the explicit parameter map. At each admissible real
point the complex Jacobian equals the complexification of the real Jacobian.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

def cPhi (z : Axes) : Axes :=
  ((z.2-z.1)^3*(cForce z.2 z.1 - cForce z.1 z.2)/2,
   (z.2+z.1)^3*(cForce z.2 z.1 + cForce z.1 z.2)/2)

theorem real_cPhi (x : Plane) : cPhi (realPair x) = realPair (phi x) := by
  simp [cPhi, realPair, phi, real_cForce]

lemma smooth_cPhi {x : Plane} (ha : 0 < x.1) (hb : 0 < x.2) :
    ContDiffAt ℂ 1 cPhi (realPair x) := by
  have h₁ : ContDiffAt ℂ 1 (fun z : Axes => cForce z.1 z.2) (realPair x) :=
    cForce_smooth ha hb
  have h₂ : ContDiffAt ℂ 1 (fun z : Axes => cForce z.2 z.1) (realPair x) :=
    (cForce_smooth hb ha).comp (realPair x) (f := fun z : Axes => (z.2,z.1)) (by fun_prop)
  unfold cPhi
  fun_prop

def extendR : Plane →L[ℝ] Axes :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma real_derivative {x : Plane} (hf : DifferentiableAt ℂ cPhi (realPair x))
    (hr : DifferentiableAt ℝ phi x) (v : Plane) :
    fderiv ℂ cPhi (realPair x) (realPair v) = realPair (fderiv ℝ phi x v) := by
  have h : HasFDerivAt cPhi (fderiv ℂ cPhi (realPair x)) (extendR x) := hf.hasFDerivAt
  have hl := (h.restrictScalars ℝ).comp x extendR.hasFDerivAt
  have ht := extendR.hasFDerivAt.comp x hr.hasFDerivAt
  have he : cPhi ∘ extendR = extendR ∘ phi := funext real_cPhi
  rw [he] at hl
  exact DFunLike.congr_fun (hl.unique ht) v

theorem complex_inverse_of_real {x : Plane} (hx : x ∈ U) (hr : DifferentiableAt ℝ phi x)
    (hd : detPlane (fderiv ℝ phi x) < 0) : invertibleGerm cPhi (realPair x) := by
  have hc := smooth_cPhi hx.1 (hx.1.trans hx.2)
  have H := real_derivative hc.differentiableAt_one hr
  apply inverse_of_det hc
  have h₁ : realPair e₁ = (1,0) := by simp [realPair,e₁]
  have h₂ : realPair e₂ = (0,1) := by simp [realPair,e₂]
  rw [detC, ← h₁, ← h₂, H, H]
  simpa only [realPair, detPlane, Complex.ofReal_sub, Complex.ofReal_mul] using
    (Complex.ofReal_ne_zero.mpr hd.ne)

end Ellipsoid.Germs
