module

public import Ellipsoids.Theorem

@[expose] public section

/-!
Riemann's original scaling and the two possible orders of the equatorial
axes. The parameter g here is the product ε π and the volume is ρ³.
-/
noncomputable section
open Filter Set Topology MeasureTheory
namespace Ellipsoid

def conclusion (V : Set Plane) (f : Plane → ℝ) : Prop :=
  (∃! x, x ∈ V ∧ HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x) ∧
  ∀ x ∈ V, ContDiffAt ℝ 2 f x ∧
    (HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x → f x < 0 ∧ positiveHessian f x ∧
      ∀ y ∈ V, y ≠ x → f x < f y)

private lemma conclusion.transfer {V W : Set Plane} {f g : Plane → ℝ}
    (hf : conclusion V f) (L : Plane ≃L[ℝ] Plane) (hw : IsOpen W)
    (hmem : ∀ x, x ∈ W ↔ L x ∈ V)
    {k : ℝ} (hk : 0 < k) (heq : ∀ x ∈ W, g x = k * f (L x)) :
    conclusion W g := by
  have he (x : Plane) (hx : x ∈ W) : g =ᶠ[𝓝 x] k • (f ∘ L) := by
    filter_upwards [hw.mem_nhds hx] with y hy
    exact heq y hy
  have hl (x : Plane) : HasFDerivAt L (L : Plane →L[ℝ] Plane) x := L.hasFDerivAt
  have stat (x : Plane) (hx : x ∈ W) : HasFDerivAt g (0 : Plane →L[ℝ] ℝ) x ↔
      HasFDerivAt f (0 : Plane →L[ℝ] ℝ) (L x) := by
    have hs := ((hf.2 _ ((hmem x).mp hx)).1.differentiableAt (by norm_num)).hasFDerivAt
    have ht := (((hs.comp x (hl x)).const_smul k).congr_of_eventuallyEq (he x hx))
    constructor
    · intro hg
      have hz := (smul_eq_zero.mp (ht.unique hg)).resolve_left hk.ne'
      have h0 : fderiv ℝ f (L x) = 0 := by
        apply ContinuousLinearMap.ext
        intro d
        simpa using DFunLike.congr_fun hz (L.symm d)
      rwa [h0] at hs
    · intro h
      simpa using ((h.comp x (hl x)).const_smul k).congr_of_eventuallyEq (he x hx)
  constructor
  · obtain ⟨y,⟨hy,hc⟩,hu⟩ := hf.1
    have hx := (hmem (L.symm y)).mpr (by simpa)
    refine ⟨L.symm y,⟨hx,(stat _ hx).mpr (by simpa)⟩,?_⟩
    rintro x ⟨hx',hs⟩
    apply L.injective
    rw [L.apply_symm_apply]
    exact hu _ ⟨(hmem _).mp hx',(stat _ hx').mp hs⟩
  intro x hx
  have hy := (hmem _).mp hx
  have hs := (hf.2 _ hy).1
  have hL : ContDiffAt ℝ 2 L x := L.contDiff.contDiffAt
  have hsm : ContDiffAt ℝ 2 (k • (f ∘ L)) x := (hs.comp x hL).const_smul k
  refine ⟨hsm.congr_of_eventuallyEq (he x hx),fun hg => ?_⟩
  have hc := (stat x hx).mp hg
  obtain ⟨hn,hp,hm⟩ := (hf.2 _ hy).2 hc
  refine ⟨by rw [heq x hx]; exact mul_neg_of_pos_of_neg hk hn,?_,?_⟩
  · intro d hd
    have hne : L d ≠ 0 := L.map_ne_zero_iff.mpr hd
    have hz : fderiv ℝ (k • fderiv ℝ (f ∘ L)) = k • fderiv ℝ (fderiv ℝ (f ∘ L)) :=
      fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ (f ∘ L)) k
    rw [((he x hx).fderiv (𝕜 := ℝ)).fderiv_eq, fderiv_const_smul_field,hz]
    change 0 < k * fderiv ℝ (fderiv ℝ (f ∘ L)) x d d
    rw [second_comp_critical hs hL hc,(hl x).fderiv]
    exact mul_pos hk (hp _ hne)
  · intro z hz hn
    rw [heq x hx,heq z hz]
    exact mul_lt_mul_of_pos_left (hm _ ((hmem _).mp hz) (L.injective.ne hn)) hk

def physical (ρ g A B : ℝ) (x : Plane) :=
  kin A B x - 2*g*ρ^3*R (x.1^2) (x.2^2) ((ρ^3/(x.1*x.2))^2)

lemma physical_scale {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g)
    (A B : ℝ) {x : Plane} (hx : x ∈ U) :
    physical ρ g A B (ρ • x) = g*ρ^2 *
      energy (A/(g*ρ^4)) (B/(g*ρ^4)) x := by
  have ha := hx.1
  have hb := ha.trans hx.2
  have hp := mul_pos ha hb
  have hd := sub_pos.mpr hx.2
  have his : ρ^3 / (ρ*x.1*(ρ*x.2)) = ρ*(x.1*x.2)⁻¹ := by
    field_simp
  have hR := R_scale (x := x.1^2) (y := x.2^2) (z := ((x.1*x.2)⁻¹)^2)
    (by positivity) (by positivity) (by positivity) hρ
  simp only [physical,energy,kin,grav,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,his,
    mul_pow,hR,← mul_sub,← mul_add]
  field_simp

theorem dimensional {ρ g A B : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hA : 0 < A) (hB : 0 ≤ B) :
    conclusion U (physical ρ g A B) := by
  let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.smulLeft (Units.mk0 ρ⁻¹ (by positivity))
  have hL (x : Plane) : L x = ρ⁻¹ • x := rfl
  have hm (x : Plane) : x ∈ U ↔ L x ∈ U := by
    have hi := inv_pos.mpr hρ
    simp only [hL,U,Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      mul_pos_iff_of_pos_left hi,mul_lt_mul_iff_right₀ hi]
  have h : conclusion U (energy (A/(g*ρ^4)) (B/(g*ρ^4))) :=
    riemann (div_pos hA (by positivity)) (div_nonneg hB (by positivity))
  apply h.transfer L open_U hm (k := g*ρ^2) (by positivity)
  intro x hx
  have he := physical_scale hρ hg A B ((hm x).mp hx)
  rw [show ρ • L x = x from (hL x ▸ smul_inv_smul₀ hρ.ne' x)] at he
  exact he

def opposite : Set Plane := {x | 0 < x.2 ∧ x.2 < x.1}

lemma physical_swap (ρ g A B : ℝ) (x : Plane) :
    physical ρ g A B x = physical ρ g A B x.swap := by
  simp only [physical,kin,Prod.fst_swap,Prod.snd_swap,mul_comm x.2 x.1,add_comm x.1 x.2,
    show (x.1-x.2)^2 = (x.2-x.1)^2 by ring]
  unfold R kernel
  rw [show (fun t : ℝ => 1 / Real.sqrt ((t+x.2^2)*(t+x.1^2)*(t+(ρ^3/(x.1*x.2))^2))) =
      (fun t : ℝ => 1 / Real.sqrt ((t+x.1^2)*(t+x.2^2)*(t+(ρ^3/(x.1*x.2))^2))) by
    funext t
    rw [mul_comm (t+x.2^2) (t+x.1^2)]]

/-- The original two ordered chambers, with arbitrary prescribed volume and strength. -/
theorem both_chambers {ρ g A B : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hA : 0 < A) (hB : 0 ≤ B) :
    conclusion U (physical ρ g A B) ∧ conclusion opposite (physical ρ g A B) := by
  have h := dimensional hρ hg hA hB
  have ho : IsOpen opposite :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  refine ⟨h,h.transfer (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) ho (fun _ => Iff.rfl) one_pos ?_⟩
  intro x _
  rw [one_mul]
  exact physical_swap ρ g A B x

/-- The central potential in the original convention with dimensionless Δ. -/
def centralH (a b c : ℝ) :=
  Real.pi * ∫ t in Ioi (0:ℝ),
    1 / Real.sqrt ((1+t/a^2)*(1+t/b^2)*(1+t/c^2))

lemma centralH_formula {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    centralH a b c = Real.pi * (a*b*c) * R (a^2) (b^2) (c^2) := by
  rw [centralH, R, mul_assoc Real.pi (a*b*c), ← MeasureTheory.integral_const_mul (a*b*c)]
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : (1+t/a^2)*(1+t/b^2)*(1+t/c^2) =
      ((t+a^2)*(t+b^2)*(t+c^2))/(a*b*c)^2 := by
    field_simp
    ring
  dsimp only
  rw [h, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity), kernel, one_div,
    inv_div, mul_one_div]

def article9 (ρ ε A B : ℝ) (x : Plane) :=
  A/(x.1-x.2)^2 + B/(x.1+x.2)^2 - 2*ε*centralH x.1 x.2 (ρ^3/(x.1*x.2))

lemma article9_physical {ρ : ℝ} (hρ : 0 < ρ) (ε A B : ℝ) {x : Plane}
    (ha : 0 < x.1) (hb : 0 < x.2) :
    article9 ρ ε A B x = physical ρ (ε*Real.pi) A B x := by
  rw [article9, physical, kin, centralH_formula ha hb (by positivity),
    mul_div_cancel₀ _ (mul_pos ha hb).ne',add_comm x.1 x.2,
    show (x.1-x.2)^2 = (x.2-x.1)^2 by ring]
  ring

theorem article9_both {ρ ε A B : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hA : 0 < A) (hB : 0 ≤ B) :
    conclusion U (article9 ρ ε A B) ∧ conclusion opposite (article9 ρ ε A B) := by
  obtain ⟨h,h'⟩ := both_chambers hρ (mul_pos hε Real.pi_pos) hA hB
  have ho : IsOpen opposite :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
  constructor
  · apply h.transfer (ContinuousLinearEquiv.refl ℝ Plane) open_U (fun _ => Iff.rfl) one_pos
    intro x hx
    rw [one_mul]
    exact article9_physical hρ ε A B hx.1 (hx.1.trans hx.2)
  · apply h'.transfer (ContinuousLinearEquiv.refl ℝ Plane) ho (fun _ => Iff.rfl) one_pos
    intro x hx
    rw [one_mul]
    exact article9_physical hρ ε A B (hx.1.trans hx.2) hx.1

end Ellipsoid

#print axioms Ellipsoid.centralH_formula
#print axioms Ellipsoid.article9_both
#print axioms Ellipsoid.physical_scale
#print axioms Ellipsoid.both_chambers
