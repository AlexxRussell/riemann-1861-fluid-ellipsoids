module

public import Mathlib

@[expose] public section

/-! Riemann's volume-normalized two-axis problem. -/

noncomputable section
open Real MeasureTheory Set
namespace Ellipsoid

abbrev Plane := ℝ × ℝ

def U : Set Plane := {x | 0 < x.1 ∧ x.1 < x.2}

def kernel (x y z t : ℝ) : ℝ :=
  1 / Real.sqrt ((t + x) * (t + y) * (t + z))

def R (x y z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), kernel x y z t

def grav (x : Plane) : ℝ := R (x.1 ^ 2) (x.2 ^ 2) (((x.1 * x.2)⁻¹) ^ 2)

def kin (A B : ℝ) (x : Plane) : ℝ :=
  A / (x.2 - x.1) ^ 2 + B / (x.2 + x.1) ^ 2

def energy (A B : ℝ) (x : Plane) : ℝ := kin A B x - 2 * grav x

def chart (x : Plane) : Plane := (log (x.1 + x.2), log (x.1 * x.2))

def H : Set Plane := {w | 4 * exp w.2 < (exp w.1) ^ 2}

def axes (w : Plane) : Plane :=
  ((exp w.1 - √((exp w.1) ^ 2 - 4 * exp w.2)) / 2,
   (exp w.1 + √((exp w.1) ^ 2 - 4 * exp w.2)) / 2)

def rot (A B : ℝ) (w : Plane) : ℝ :=
  A / ((exp w.1) ^ 2 - 4 * exp w.2) + B / (exp w.1) ^ 2

def shift (x y z : ℝ) : ℝ := √(x * y) + √(y * z) + √(z * x)

def stationary (A B : ℝ) (x : Plane) : Prop :=
  HasFDerivAt (energy A B) (0 : Plane →L[ℝ] ℝ) x

def positiveHessian (f : Plane → ℝ) (x : Plane) : Prop :=
  ∀ d : Plane, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x d d

end Ellipsoid
