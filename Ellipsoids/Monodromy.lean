module

public import Ellipsoids.Series

@[expose] public section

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
  rw [loopRoot, loopBase, mul_pow, ← Complex.exp_natCast_mul]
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
