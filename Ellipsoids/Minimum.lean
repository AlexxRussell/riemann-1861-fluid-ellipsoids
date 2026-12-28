module

public import Ellipsoids.Shapes

@[expose] public section

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Ellipsoid

/-- Multiplying through by the square of the scale removes the kinetic denominators. -/
private theorem scaled_energy_le {A B : ℝ} {x : Plane} (hx : x ∈ U)
    {k : ℝ} (hk : 1 ≤ k) (hscale : grav x / k ≤ grav (k • x)) :
    k ^ 2 * energy A B (k • x) + k * (2 * grav x) ≤ kin A B x := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hdiff : 0 < x.2 - x.1 := sub_pos.mpr hx.2
  have hsum : 0 < x.2 + x.1 := add_pos (hx.1.trans hx.2) hx.1
  have hkin : k ^ 2 * kin A B (k • x) = kin A B x := by
    simp only [kin, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_sub, ← mul_add]
    rw [mul_add]
    congr 1 <;> field_simp
  have hg := (div_le_iff₀ hk0).mp hscale
  unfold energy
  linarith only [hkin, mul_le_mul_of_nonneg_left hg hk0.le]

theorem stationary_neg_aux {A B : ℝ} {x : Plane} (hx : x ∈ U) (hs : stationary A B x)
    (hpos : 0 < grav x)
    (hscale : ∀ k : ℝ, 1 ≤ k → grav x / k ≤ grav (k • x)) :
    energy A B x < 0 := by
  have hpath : HasDerivAt (fun k : ℝ => energy A B (k • x)) 0 1 := by
    unfold stationary at hs
    exact hs.comp_hasDerivAt_of_eq 1 ((hasDerivAt_id' (1 : ℝ)).smul_const x) (one_smul ℝ x).symm
  let f := fun k : ℝ => k ^ 2 * energy A B (k • x) + k * (2 * grav x)
  have hf : HasDerivAt f (2 * energy A B x + 2 * grav x) 1 := by
    have hid := hasDerivAt_id' (1 : ℝ)
    simpa [f] using ((hid.fun_pow 2).fun_mul hpath).fun_add (hid.mul_const (2 * grav x))
  have hf1 : f 1 = kin A B x := by simp [f, energy]
  have hd : 2 * energy A B x + 2 * grav x ≤ 0 := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hgt : 1 < k := hk
    rw [slope_def_field, hf1]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (scaled_energy_le hx hgt.le (hscale k hgt.le))) (sub_nonneg.mpr hgt.le)
  linarith

private theorem trial_mem : ((1, 2) : Plane) ∈ U := by
  norm_num [U]

private theorem exists_negative_energy {A B : ℝ} (hpos : 0 < grav (1, 2))
    (hscale : ∀ k : ℝ, 1 ≤ k → grav (1, 2) / k ≤ grav (k • ((1, 2) : Plane))) :
    ∃ y ∈ U, energy A B y < 0 := by
  let p : Plane := (1, 2)
  obtain ⟨k, hk⟩ := exists_gt (max 1 (kin A B p / (2 * grav p)))
  obtain ⟨hk1, hk2⟩ := max_lt_iff.mp hk
  have hk0 := zero_lt_one.trans hk1
  have hkkin := (div_lt_iff₀ (show 0 < 2 * grav p from mul_pos two_pos hpos)).mp hk2
  have hmem : k • p ∈ U :=
    ⟨mul_pos hk0 trial_mem.1, mul_lt_mul_of_pos_left trial_mem.2 hk0⟩
  refine ⟨k • p, hmem, ?_⟩
  have hle := scaled_energy_le (A := A) (B := B) trial_mem hk1.le (hscale k hk1.le)
  exact neg_of_mul_neg_right ((add_lt_iff_neg_right _).mp (hle.trans_lt hkkin)) (sq_nonneg k)

/-- The volume constraint bounds the radicand below by both 1 and t³.
Comparing with a fixed point of U then gives an integrable majorant. -/
private theorem kernel_le_trial {x : Plane} (hx : x ∈ U) {t : ℝ} (ht : 0 < t) :
    kernel (x.1 ^ 2) (x.2 ^ 2) (((x.1 * x.2)⁻¹) ^ 2) t ≤
      4 * kernel (1 ^ 2) (2 ^ 2) (((1 * 2)⁻¹) ^ 2) t := by
  let D := (t + x.1 ^ 2) * (t + x.2 ^ 2) * (t + ((x.1 * x.2)⁻¹) ^ 2)
  have hprod : x.1 * x.2 ≠ 0 := (mul_pos hx.1 (hx.1.trans hx.2)).ne'
  have h1 : 1 ≤ D := by
    calc
      (1 : ℝ) = x.1 ^ 2 * x.2 ^ 2 * ((x.1 * x.2)⁻¹) ^ 2 := by
        rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hprod, one_pow]
      _ ≤ D := by
        unfold D
        gcongr <;> exact le_add_of_nonneg_left ht.le
  have ht3 : t * t * t ≤ D := by
    unfold D
    gcongr <;> exact le_add_of_nonneg_right (sq_nonneg _)
  have hD : (t + 1 ^ 2) * (t + 2 ^ 2) * (t + ((1 * 2)⁻¹) ^ 2) ≤ 4 ^ 2 * D := by
    -- (t + 1)(t - 1)² ≥ 0 gives t² + t ≤ t³ + 1.
    have hpoly := mul_nonneg (show 0 ≤ t + 1 by positivity) (sq_nonneg (t - 1))
    norm_num
    linarith only [h1, ht3, hpoly]
  have hs := Real.sqrt_le_sqrt hD
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] at hs
  unfold kernel
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hs

private theorem grav_le_trial (hpos : ∀ x ∈ U, 0 < grav x) (x : Plane) (hx : x ∈ U) :
    grav x ≤ 4 * grav (1, 2) := by
  have hi := hpos x hx
  have hj := hpos _ trial_mem
  unfold grav R at hi hj ⊢
  rw [← integral_const_mul]
  refine setIntegral_mono_on (Integrable.of_integral_ne_zero hi.ne')
    ((Integrable.of_integral_ne_zero hj.ne').const_mul 4) measurableSet_Ioi ?_
  exact fun _ ht => kernel_le_trial hx ht

/-- Closed polynomial constraints keep the negative sublevel away from both a = 0
and a = b. This gives a compact set contained entirely in the domain of continuity. -/
private theorem compact_cover {A B E : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hE : E < 0)
    (hdecay : ∀ {δ : ℝ}, 0 < δ → ∃ M : ℝ, 1 ≤ M ∧ ∀ x : Plane, x ∈ U →
      δ ≤ grav x → x.2 ≤ M ∧ (x.1 * x.2)⁻¹ ≤ M)
    (hpos : ∀ x ∈ U, 0 < grav x) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ U ∧ ∀ x ∈ U, energy A B x ≤ E → x ∈ K := by
  obtain ⟨M, _, hM⟩ := hdecay (div_pos (neg_pos.mpr hE) two_pos)
  let C := 8 * grav (1, 2)
  let K := Icc ((0, 0) : Plane) (M, M) ∩
    {x : Plane | 1 ≤ M * (x.1 * x.2)} ∩
    {x : Plane | x.1 ≤ x.2} ∩
    {x : Plane | A ≤ C * (x.2 - x.1) ^ 2}
  refine ⟨K, ?_, ?_, ?_⟩
  · unfold K
    refine IsCompact.inter_right (IsCompact.inter_right (isCompact_Icc.inter_right ?_) ?_) ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_fst continuous_snd
    · exact isClosed_le continuous_const (by fun_prop)
  · rintro x ⟨⟨⟨hbox, hp⟩, hab⟩, hgap⟩
    refine ⟨lt_of_le_of_ne hbox.1.1 ?_, lt_of_le_of_ne hab ?_⟩
    · intro h
      change 0 = x.1 at h
      change 1 ≤ M * (x.1 * x.2) at hp
      rw [← h, zero_mul, mul_zero] at hp
      exact zero_lt_one.not_ge hp
    · intro h
      change A ≤ C * (x.2 - x.1) ^ 2 at hgap
      simp [h] at hgap
      exact hA.not_ge hgap
  · intro x hx he
    have hb := hx.1.trans hx.2
    have hterm : 0 ≤ B / (x.2 + x.1) ^ 2 := div_nonneg hB (sq_nonneg _)
    have hgap : 0 < (x.2 - x.1) ^ 2 := pow_pos (sub_pos.mpr hx.2) _
    unfold energy kin at he
    have hg : -E / 2 ≤ grav x := by
      linarith only [he, hterm, div_pos hA hgap]
    obtain ⟨hbM, hpM⟩ := hM x hx hg
    have hkin : A / (x.2 - x.1) ^ 2 ≤ C := by
      unfold C
      linarith only [he, hterm, hE, grav_le_trial hpos x hx]
    have hbox : x ∈ Icc ((0, 0) : Plane) (M, M) :=
      ⟨⟨hx.1.le, hb.le⟩, ⟨hx.2.le.trans hbM, hbM⟩⟩
    have hp := (inv_le_iff_one_le_mul₀ (mul_pos hx.1 hb)).mp hpM
    exact ⟨⟨⟨hbox, hp⟩, hx.2.le⟩, (div_le_iff₀ hgap).mp hkin⟩

theorem minimum_aux {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hcont : ContinuousOn (energy A B) U)
    (hdecay : ∀ {δ : ℝ}, 0 < δ → ∃ M : ℝ, 1 ≤ M ∧ ∀ x : Plane, x ∈ U →
      δ ≤ grav x → x.2 ≤ M ∧ (x.1 * x.2)⁻¹ ≤ M)
    (hpos : ∀ x ∈ U, 0 < grav x)
    (hscale : ∀ x ∈ U, ∀ k : ℝ, 1 ≤ k → grav x / k ≤ grav (k • x)) :
    ∃ x ∈ U, energy A B x < 0 ∧ ∀ y ∈ U, energy A B x ≤ energy A B y := by
  obtain ⟨p, hp, hneg⟩ := exists_negative_energy (A := A) (B := B)
    (hpos _ trial_mem) (hscale _ trial_mem)
  obtain ⟨K, hc, hsub, hcover⟩ := compact_cover hA hB hneg hdecay hpos
  have hpK := hcover p hp le_rfl
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨p, hpK⟩ (hcont.mono hsub)
  have hxp := isMinOn_iff.mp hmin p hpK
  refine ⟨x, hsub hx, hxp.trans_lt hneg, ?_⟩
  intro y hy
  rcases le_total (energy A B y) (energy A B p) with h | h
  · exact isMinOn_iff.mp hmin y (hcover y hy h)
  · exact hxp.trans h

end Ellipsoid
