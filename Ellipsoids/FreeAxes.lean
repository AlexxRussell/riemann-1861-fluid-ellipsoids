module

public import Ellipsoids.Potential
public import Ellipsoids.IntegralBounds
public import Ellipsoids.Duplication

@[expose] public section

/-!
Three independent positive semiaxes. Homogeneity transfers the volume-one
midpoint inequality to the log sum, log product and log third axis jointly.
-/
noncomputable section
open Real Set
namespace Ellipsoid

theorem integralLaws : IntegralLaws where
  pos := R_pos
  mono := R_mono
  scale := R_scale
  dup := R_dup

def joint (w : Plane) (t : ℝ) : ℝ := R ((axes w).1^2) ((axes w).2^2) ((exp t)^2)

private def offset (w : Plane) (t : ℝ) : ℝ := (w.2+t)/3

private def reduce (w : Plane) (t : ℝ) : Plane :=
  (w.1-offset w t, w.2-2*offset w t)

private lemma admissible {w : Plane} (hw : w ∈ H) (t : ℝ) : reduce w t ∈ H := by
  rw [mem_H_iff] at hw ⊢
  simp only [reduce]
  linarith

private lemma scaled_axes {w : Plane} (hw : w ∈ H) (t : ℝ) :
    exp (offset w t) • axes (reduce w t) = axes w := by
  let x := axes (reduce w t)
  let k := offset w t
  have hx : x ∈ U := axes_mem (admissible hw t)
  have hk : exp k • x ∈ U := by
    exact ⟨mul_pos (exp_pos k) hx.1, mul_lt_mul_of_pos_left hx.2 (exp_pos k)⟩
  have h := axes_values (admissible hw t)
  have hs : x.1 + x.2 = exp (w.1-k) := h.1
  have hp : x.1 * x.2 = exp (w.2-2*k) := h.2
  have he : chart (exp k • x) = w := by
    apply Prod.ext
    · change log (exp k*x.1 + exp k*x.2) = _
      rw [← mul_add, hs, ← exp_add, log_exp]
      ring
    · change log (exp k*x.1 * (exp k*x.2)) = _
      rw [show exp k*x.1 * (exp k*x.2) = exp k * exp k * (x.1*x.2) by ring, hp,
        ← exp_add, ← exp_add, log_exp]
      ring
  exact (axes_chart hk).symm.trans (congrArg axes he)

private lemma joint_value {w : Plane} (hw : w ∈ H) (t : ℝ) :
    log (joint w t) = log (grav (axes (reduce w t))) - offset w t := by
  let x := axes (reduce w t)
  let k := offset w t
  have hx : x ∈ U := axes_mem (admissible hw t)
  have ha := hx.1
  have hb := ha.trans hx.2
  have hz : exp k * (x.1*x.2)⁻¹ = exp t := by
    have hp : x.1 * x.2 = exp (w.2-2*k) := (axes_values (admissible hw t)).2
    rw [hp, ← exp_neg, ← exp_add]
    congr 1
    dsimp [k,offset]
    ring
  have he : joint w t = grav x / exp k := by
    unfold joint
    rw [← scaled_axes hw t]
    change R ((exp k*x.1)^2) ((exp k*x.2)^2) ((exp t)^2) = _
    rw [← hz, mul_pow, mul_pow, mul_pow]
    exact R_scale (by positivity) (by positivity) (by positivity) (exp_pos k)
  rw [he, log_div (grav_pos integralLaws hx).ne' (exp_pos k).ne', log_exp]

theorem joint_midpoint {u v : Plane} (hu : u ∈ H) (hv : v ∈ H) (t r : ℝ) :
    log (joint u t) + log (joint v r) ≤ 2*log (joint (center u v) ((t+r)/2)) := by
  have h := gravity_midpoint integralLaws (admissible hu t) (admissible hv r)
  have he : reduce (center u v) ((t+r)/2) = center (reduce u t) (reduce v r) := by
    ext <;> simp only [reduce,center,offset] <;> ring
  rw [joint_value hu, joint_value hv, joint_value (center_mem hu hv), he]
  have hf : 2*offset (center u v) ((t+r)/2) = offset u t + offset v r := by
    simp only [center,offset]
    ring
  linarith

end Ellipsoid
