module

public import Ellipsoids.Geometric

@[expose] public section

/-! The limit of the last squared argument is inversely proportional
to the square of the gravitational integral. -/
noncomputable section
open Real Set Filter Topology
namespace Ellipsoid

lemma grav_pos (L : IntegralLaws) {x : Plane} (hx : x ∈ U) : 0 < grav x := by
  obtain ⟨ha,hab⟩ := hx
  have hb := ha.trans hab
  unfold grav
  exact L.pos (by positivity) (by positivity) (by positivity)

lemma mean_pos (L : IntegralLaws) {w : Plane} (hw : w ∈ H) :
    0 < (start w).mean := by
  have h1 : 0 < R 1 1 1 := L.pos one_pos one_pos one_pos
  have h2 : 0 < (start w).value := grav_pos L (axes_mem hw)
  unfold Triple.mean
  positivity

lemma limit_GM (L : IntegralLaws) : GM (fun w => (start w).mean) := by
  refine ⟨fun _ hw => mean_pos L hw, ?_⟩
  intro u hu v hv
  have lim (w : Plane) (hw : w ∈ H) :
      Tendsto (fun n : ℕ => ((start w).seq (n+1)).z) atTop (𝓝 (start w).mean) :=
    (Triple.tendsto_z L (start_pos hw)).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto' ((lim _ (center_mem hu hv)).pow 2)
    ((lim u hu).mul (lim v hv)) (fun n => (iterates_GM n).last.mid u hu v hv)

lemma log_mean (L : IntegralLaws) {w : Plane} (hw : w ∈ H) :
    log (start w).mean = 2 * (log (R 1 1 1) - log (grav (axes w))) := by
  have h1 : 0 < R 1 1 1 := L.pos one_pos one_pos one_pos
  change log ((R 1 1 1 / grav (axes w)) ^ 2) = _
  rw [log_pow, log_div h1.ne' (grav_pos L (axes_mem hw)).ne']
  norm_num

theorem gravity_midpoint (L : IntegralLaws) {u v : Plane} (hu : u ∈ H) (hv : v ∈ H) :
    log (grav (axes u)) + log (grav (axes v)) ≤
      2 * log (grav (axes (center u v))) := by
  have h := log_le_log (pow_pos (mean_pos L (center_mem hu hv)) 2)
    ((limit_GM L).mid u hu v hv)
  rw [log_pow, log_mul (mean_pos L hu).ne' (mean_pos L hv).ne', log_mean L (center_mem hu hv),
    log_mean L hu, log_mean L hv] at h
  norm_num at h
  linarith

lemma grav_scale_lower (L : IntegralLaws) (x : Plane) (hx : x ∈ U) (k : ℝ) (hk : 1 ≤ k) :
    grav x / k ≤ grav (k • x) := by
  obtain ⟨ha,hab⟩ := hx
  have hb := ha.trans hab
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  let c := (x.1 * x.2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have he : 0 < k * x.1 * (k * x.2) := by positivity
  have h1 : (k * x.1 * (k * x.2))⁻¹ ≤ c := by
    unfold c
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (mul_pos ha hb)
    exact mul_le_mul (le_mul_of_one_le_left ha.le hk)
        (le_mul_of_one_le_left hb.le hk) hb.le (mul_pos hk0 ha).le
  have h2 : ((k * x.1 * (k * x.2))⁻¹)^2 ≤ k^2*c^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (inv_pos.mpr he).le (h1.trans (le_mul_of_one_le_left hc.le hk)) 2
  change R (x.1^2) (x.2^2) (c^2) / k ≤
    R ((k*x.1)^2) ((k*x.2)^2) (((k*x.1*(k*x.2))⁻¹)^2)
  rw [← L.scale (by positivity) (by positivity) (by positivity) hk0, mul_pow k x.1, mul_pow k x.2]
  exact L.mono (by positivity) (by positivity) (by positivity) le_rfl le_rfl h2

lemma grav_box (L : IntegralLaws) (m : ℝ) (hm : 0 < m) :
    ∃ C : ℝ, ∀ x ∈ U, m ≤ x.1 → x.2 ≤ 1/m → grav x ≤ C := by
  refine ⟨R (m^2) (m^2) ((m^2)^2), ?_⟩
  intro x hx h1 h2
  have ha := hx.1
  have hb := ha.trans hx.2
  have hc : m^2 ≤ (x.1 * x.2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul (hx.2.le.trans h2) h2 hb.le (by positivity)
    calc
      m^2 * (x.1*x.2) ≤ m^2 * (1/m * (1/m)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 1 := by field_simp
  exact L.mono (by positivity) (by positivity) (by positivity)
    (pow_le_pow_left₀ hm.le h1 _) (pow_le_pow_left₀ hm.le (h1.trans hx.2.le) _)
    (pow_le_pow_left₀ (sq_nonneg _) hc _)

end Ellipsoid
