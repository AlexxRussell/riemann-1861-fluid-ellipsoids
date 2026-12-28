module

public import Ellipsoids.Ramification

@[expose] public section

/-!
The biholomorphic normal form of the parameter map at the sphere.
The fourth power and its coefficient follow from the integral identities.
-/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

def fourthRoot (z : ℂ) := z ^ ((↑(4:ℕ) : ℂ)⁻¹)

lemma fourthRoot_pow (z : ℂ) : (fourthRoot z)^4 = z :=
  Complex.cpow_nat_inv_pow z (by norm_num : (4:ℕ) ≠ 0)

def normal (z : Axes) : Axes :=
  ((z.2-z.1) * fourthRoot (Q z), (cPhi z).2)

theorem normal_form :
    ∀ᶠ z in 𝓝 sphere, cPhi z = ((normal z).1 ^ 4, (normal z).2) := by
  filter_upwards [first_component] with z hz
  apply Prod.ext
  · simp only [normal,mul_pow,fourthRoot_pow,hz]
  · rfl

lemma phi_sphere : cPhi sphere = 0 := by
  have h := diagonal_component.self_of_nhds
  norm_num at h
  apply Prod.ext
  · simp [sphere,cPhi]
  · exact h

lemma normal_sphere : normal sphere = 0 := by
  rw [normal,phi_sphere]
  simp [sphere]

private lemma root_smooth : ContDiffAt ℂ 1 (fun z => fourthRoot (Q z)) sphere := by
  have h : Q sphere ∈ Complex.slitPlane := by
    rw [Q_sphere,Complex.mem_slitPlane_iff]
    left
    norm_num
  have ha : AnalyticAt ℂ fourthRoot (Q sphere) :=
    analyticAt_id.cpow analyticAt_const h
  exact ha.contDiffAt.comp sphere smooth_Q

lemma normal_smooth : ContDiffAt ℂ 1 normal sphere := by
  have hc : ContDiffAt ℂ 1 cPhi sphere := by
    simpa only [realPair,Complex.ofReal_one,sphere] using
      (smooth_cPhi (x := (1,1)) (by norm_num) (by norm_num))
  exact (ContDiffAt.mul (by fun_prop : ContDiffAt ℂ 1 (fun z : Axes => z.2-z.1) sphere)
    root_smooth).prodMk hc.snd

theorem diagonal_derivative :
    HasDerivAt (fun m : ℂ => (cPhi (m,m)).2) (64/5 : ℂ) 1 := by
  have hd : HasDerivAt (fun m : ℂ => 8*(m^4-(m^2)⁻¹)) 48 1 := by
    have hi := hasDerivAt_id' (1:ℂ)
    refine (((hi.pow 4).fun_sub ((hi.pow 2).inv (by simp))).const_mul 8).congr_deriv ?_
    norm_num
  have hh := (smooth_J.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq (1:ℂ)
    ((hasDerivAt_id' (1:ℂ)).prodMk (hasDerivAt_id' (1:ℂ))) rfl)
  refine (HasDerivAt.congr_of_eventuallyEq ?_ diagonal_component)
  refine (hd.fun_mul hh).congr_deriv ?_
  change 48 * J sphere + 8 * ((1:ℂ)^4 - (1^2)⁻¹) * _ = _
  rw [J_sphere]
  norm_num

private lemma deriv_fst {f : ℂ → Axes} {v : Axes} {t : ℂ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).1) v.1 t :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h

private lemma deriv_snd {f : ℂ → Axes} {v : Axes} {t : ℂ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).2) v.2 t :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h

private lemma first_differential (v : Axes) :
    (fderiv ℂ normal sphere v).1 = (v.2-v.1) * fourthRoot (Q sphere) := by
  have hp : HasDerivAt (fun t : ℂ => sphere + t • v) v 0 := by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℂ) sphere).fun_add
      ((hasDerivAt_id' (0:ℂ)).smul_const v)
  have hn := normal_smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ)
    hp (by simp)
  have hr := root_smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ)
    hp (by simp)
  have he := (deriv_fst hn).unique (((deriv_snd hp).fun_sub (deriv_fst hp)).fun_mul hr)
  simpa only [Function.comp_apply,zero_smul,add_zero,sphere,sub_self,zero_mul] using he

private lemma second_differential :
    (fderiv ℂ normal sphere (1,1)).2 = 64/5 := by
  have h := normal_smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq (1:ℂ)
    ((hasDerivAt_id' (1:ℂ)).prodMk (hasDerivAt_id' (1:ℂ))) rfl
  exact (deriv_snd h).unique diagonal_derivative

theorem normal_inverse : invertibleGerm normal sphere := by
  apply local_inverse normal_smooth
  intro v hv
  have hz := first_differential v
  rw [hv] at hz
  have hq : fourthRoot (Q sphere) ≠ 0 := by
    intro he
    have hh := fourthRoot_pow (Q sphere)
    rw [he,Q_sphere] at hh
    norm_num at hh
  have he : v.2 = v.1 := sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hq)
  have he' : v = v.1 • ((1,1) : Axes) := by ext <;> simp [he]
  have h2 := congrArg Prod.snd hv
  rw [he',map_smul,Prod.smul_snd,second_differential,smul_eq_mul] at h2
  have hx : v.1 = 0 := (mul_eq_zero.mp h2).resolve_right (by norm_num)
  exact Prod.ext hx (he.trans hx)

end Ellipsoid.Germs
