module

public import Ellipsoids.Shapes

@[expose] public section

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Ellipsoid

private def dupSubst (x y z s : ℝ) : ℝ :=
  (s + shift (s + x) (s + y) (s + z) - shift x y z) / 4

/-- The square root of the transformed cubic, in terms of the three original roots. -/
private def dupScale (a b c : ℝ) : ℝ :=
  (a + b) * (a + c) * (b + c) / 8

private def dupJac (x y z s : ℝ) : ℝ :=
  dupScale √(s + x) √(s + y) √(s + z) / (√(s + x) * √(s + y) * √(s + z))

private theorem deriv_sqrt_pair {s x y : ℝ} (hx : 0 < s + x) (hy : 0 < s + y) :
    HasDerivAt (fun t => √((t + x) * (t + y)))
      ((√(s + y) ^ 2 + √(s + x) ^ 2) / (2 * (√(s + x) * √(s + y)))) s := by
  simpa only [one_mul, mul_one, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le,
    Real.sqrt_mul hx.le] using
    (((hasDerivAt_id' s).add_const x).fun_mul ((hasDerivAt_id' s).add_const y)).sqrt
      (mul_pos hx hy).ne'

private theorem dupScale_div {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    dupScale a b c / (a * b * c) =
      (1 + ((b ^ 2 + a ^ 2) / (2 * (a * b)) + (c ^ 2 + b ^ 2) / (2 * (b * c)) +
        (a ^ 2 + c ^ 2) / (2 * (c * a)))) / 4 := by
  unfold dupScale
  field_simp
  ring

private theorem hasDerivAt_dupSubst {x y z s : ℝ}
    (hx : 0 < s + x) (hy : 0 < s + y) (hz : 0 < s + z) :
    HasDerivAt (dupSubst x y z) (dupJac x y z s) s := by
  unfold dupJac
  rw [dupScale_div (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy) (Real.sqrt_pos.2 hz)]
  have h := ((deriv_sqrt_pair hx hy).add (deriv_sqrt_pair hy hz)).add (deriv_sqrt_pair hz hx)
  exact (((hasDerivAt_id' s).add h).sub_const (shift x y z)).div_const 4

private theorem dupSubst_range {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    StrictMonoOn (dupSubst x y z) (Ici 0) ∧ dupSubst x y z '' Ioi 0 = Ioi 0 := by
  have hm : MonotoneOn (fun s => shift (s + x) (s + y) (s + z)) (Ici 0) := by
    intro s hs t ht hst
    change 0 ≤ s at hs
    change 0 ≤ t at ht
    dsimp only [shift]
    gcongr
  have hmono : StrictMonoOn (dupSubst x y z) (Ici 0) := by
    intro s hs t ht hst
    unfold dupSubst
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (add_lt_add_of_lt_of_le hst (hm hs ht hst.le)) _) (by norm_num)
  have h0 : dupSubst x y z 0 = 0 := by simp [dupSubst]
  refine ⟨hmono, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact h0.symm.trans_lt (hmono self_mem_Ici (Ioi_subset_Ici_self hs) hs)
  · intro t ht
    change 0 < t at ht
    have ht4 : 0 ≤ 4 * t := by positivity
    have hu : t ≤ dupSubst x y z (4 * t) := by
      have h := hm self_mem_Ici (mem_Ici.mpr ht4) ht4
      simp only [zero_add] at h
      unfold dupSubst
      linarith only [h]
    have hc : Continuous (dupSubst x y z) := by
      unfold dupSubst shift
      fun_prop
    obtain ⟨s, hs, he⟩ := intermediate_value_Ioc ht4 hc.continuousOn
      (show t ∈ Ioc (dupSubst x y z 0) (dupSubst x y z (4 * t)) from ⟨h0.trans_lt ht, hu⟩)
    exact ⟨s, hs.1, he⟩

private theorem sqrt_dup_cubic {x y z s : ℝ}
    (hx : 0 < s + x) (hy : 0 < s + y) (hz : 0 < s + z) :
    √((dupSubst x y z s + (x + shift x y z) / 4) *
      (dupSubst x y z s + (y + shift x y z) / 4) *
      (dupSubst x y z s + (z + shift x y z) / 4)) =
      dupScale √(s + x) √(s + y) √(s + z) := by
  let a := √(s + x)
  let b := √(s + y)
  let c := √(s + z)
  have ha : a ^ 2 = s + x := Real.sq_sqrt hx.le
  have hb : b ^ 2 = s + y := Real.sq_sqrt hy.le
  have hc : c ^ 2 = s + z := Real.sq_sqrt hz.le
  have h : shift (s + x) (s + y) (s + z) = a * b + b * c + c * a := by
    unfold shift
    rw [Real.sqrt_mul hx.le, Real.sqrt_mul hy.le, Real.sqrt_mul hz.le]
  have h₁ : dupSubst x y z s + (x + shift x y z) / 4 = (a + b) * (a + c) / 4 := by
    unfold dupSubst
    rw [h]
    linear_combination -ha / 4
  have h₂ : dupSubst x y z s + (y + shift x y z) / 4 = (a + b) * (b + c) / 4 := by
    unfold dupSubst
    rw [h]
    linear_combination -hb / 4
  have h₃ : dupSubst x y z s + (z + shift x y z) / 4 = (a + c) * (b + c) / 4 := by
    unfold dupSubst
    rw [h]
    linear_combination -hc / 4
  have hp : 0 ≤ dupScale a b c := by
    unfold dupScale a b c
    positivity
  rw [h₁, h₂, h₃, ← Real.sqrt_sq hp]
  congr 1
  unfold dupScale
  ring

private theorem dupJac_smul_kernel {x y z s : ℝ}
    (hx : 0 < s + x) (hy : 0 < s + y) (hz : 0 < s + z) :
    dupJac x y z s • kernel ((x + shift x y z) / 4) ((y + shift x y z) / 4)
      ((z + shift x y z) / 4) (dupSubst x y z s) = kernel x y z s := by
  unfold kernel dupJac
  rw [smul_eq_mul, sqrt_dup_cubic hx hy hz, Real.sqrt_mul (mul_pos hx hy).le,
    Real.sqrt_mul hx.le]
  have hp : 0 < dupScale √(s + x) √(s + y) √(s + z) := by
    unfold dupScale
    positivity
  field_simp

theorem R_dup {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    R x y z = R ((x + shift x y z) / 4) ((y + shift x y z) / 4)
      ((z + shift x y z) / 4) := by
  obtain ⟨hm, him⟩ := dupSubst_range hx hy hz
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (dupSubst x y z) (dupJac x y z s) (Ioi 0) s := by
    intro s hs
    change 0 < s at hs
    exact (hasDerivAt_dupSubst (add_pos hs hx) (add_pos hs hy) (add_pos hs hz)).hasDerivWithinAt
  have hi := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd
    (hm.monotoneOn.mono Ioi_subset_Ici_self)
    (kernel ((x + shift x y z) / 4) ((y + shift x y z) / 4) ((z + shift x y z) / 4))
  rw [him] at hi
  unfold R
  rw [hi]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro s hs
  change 0 < s at hs
  exact (dupJac_smul_kernel (add_pos hs hx) (add_pos hs hy) (add_pos hs hz)).symm

end Ellipsoid
