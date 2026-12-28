module

public import Ellipsoids.IntegralBounds

@[expose] public section

/-! Exact rational coefficient of the ramified germ. -/
noncomputable section
open Set MeasureTheory Real
namespace Ellipsoid.Germs

def moment (t : ℝ) := kernel 1 1 1 t * (1/(1+t) * (1 - 1/(1+t)))

private lemma shift_integral {s : ℝ} (hs : s < -1) :
    ∫ t in Ioi (0:ℝ), (t+1)^s = -(1:ℝ)/(s+1) := by
  let f : ℝ → ℝ := fun t => t+1
  have hf : MonotoneOn f (Ioi 0) := fun _ _ _ _ h => add_le_add_left h 1
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt f 1 (Ioi 0) t :=
    fun t _ => ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt
  have him : f '' Ioi 0 = Ioi 1 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mem_Ioi.mpr (lt_add_of_pos_left 1 (mem_Ioi.mp ht))
    · intro hu
      exact ⟨u-1, mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hu)), sub_add_cancel u 1⟩
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn (f' := fun _ => 1)
    measurableSet_Ioi hd hf (fun t : ℝ => t^s)
  rw [him, integral_Ioi_rpow_of_lt hs one_pos, one_rpow] at h
  simpa only [one_smul, f] using h.symm

private lemma half_power {x : ℝ} (h : 0 < x) (n : ℕ) :
    x ^ (-(n + 1/2 : ℝ)) = 1 / (x^n * √x) := by
  rw [Real.rpow_neg h.le, Real.rpow_add h, Real.rpow_natCast, Real.sqrt_eq_rpow]
  simp only [one_div]

private lemma moment_decomposition {t : ℝ} (ht : 0 < t) :
    moment t = (t+1)^(-(2+1/2 : ℝ)) - (t+1)^(-(3+1/2 : ℝ)) := by
  have hp : 0 < t+1 := by positivity
  have h₂ := half_power hp 2
  have h₃ := half_power hp 3
  simp only [Nat.cast_ofNat] at h₂ h₃
  rw [h₂, h₃, moment, kernel, add_comm 1 t, Real.sqrt_mul (mul_pos hp hp).le,
    Real.sqrt_mul hp.le, ← sq, Real.sq_sqrt hp.le]
  field_simp

theorem moment_value : (∫ t in Ioi (0:ℝ), moment t) = 4/15 := by
  have h₂ : -(2+1/2 : ℝ) < -1 := by norm_num
  have h₃ : -(3+1/2 : ℝ) < -1 := by norm_num
  have hm : -(1:ℝ) < 0 := by norm_num
  calc
    _ = ∫ t in Ioi (0:ℝ), ((t+1)^(-(2+1/2 : ℝ)) - (t+1)^(-(3+1/2 : ℝ))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ ht => moment_decomposition (mem_Ioi.mp ht))
    _ = 4/15 := by
      rw [integral_sub (integrableOn_add_rpow_Ioi_of_lt h₂ hm)
        (integrableOn_add_rpow_Ioi_of_lt h₃ hm), shift_integral h₂, shift_integral h₃]
      norm_num

end Ellipsoid.Germs
