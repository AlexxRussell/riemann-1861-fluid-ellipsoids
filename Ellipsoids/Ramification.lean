module

public import Ellipsoids.PhiGerms
public import Ellipsoids.SphereMoment

@[expose] public section

/-! Removing the apparent singularity in the first parameter at the sphere. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Ellipsoid.Germs

def sphere : Axes := (1,1)

def qFamily : Family := fun w =>
  (w.2/2 * ((1-w.2-w.2*(w.1.1*w.1.2)) / (fac w.1.1 w.2 * fac w.1.2 w.2) +
    (polar w.1)^2 / (w.1.1*w.1.2*fac (polar w.1) w.2))) * base w

def jFamily : Family := fun w =>
  (w.2*(1-w.2) / (fac w.1.1 w.2 * fac (polar w.1) w.2)) * base w

def Q := integralFamily qFamily
def J := integralFamily jFamily

@[simp] lemma fac_one (u : ℂ) : fac 1 u = 1 := by unfold fac; ring

@[simp] lemma polar_sphere : polar sphere = 1 := by simp [polar,sphere]

lemma sphere_base (u : ℂ) : base (sphere,u) = 1 := by
  simp [base, block, sphere, polar]

private lemma sphere_base_smooth (u : ℂ) (hu : u ∈ rangeU) :
    ContDiffAt ℂ 1 base (sphere,u) := by
  simpa only [Complex.ofReal_one,sphere] using
    ((base_analytic (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1) hu).contDiffAt
      (n := 1))

theorem smooth_Q : ContDiffAt ℂ 1 Q sphere := by
  apply smooth_integral
  intro u hu
  have h := sphere_base_smooth u hu
  unfold qFamily
  refine ContDiffAt.mul ?_ h
  unfold fac polar
  fun_prop (disch := simp [sphere] <;> ring_nf <;> norm_num)

theorem smooth_J : ContDiffAt ℂ 1 J sphere := by
  apply smooth_integral
  intro u hu
  have h := sphere_base_smooth u hu
  unfold jFamily
  refine ContDiffAt.mul ?_ h
  unfold fac polar
  fun_prop (disch := simp [sphere] <;> ring_nf <;> norm_num)

private lemma value_at_sphere {F : Family} (hf : ∀ u, F (sphere,u) = u*(1-u)) :
    integralFamily F sphere = 4/15 := by
  have he : integralFamily F sphere = ((∫ t in Ioi (0:ℝ), moment t : ℝ) : ℂ) := by
    unfold integralFamily
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with t
    simp only [liftWeight, hf, weight, arg, moment, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [he,moment_value]
  norm_num

theorem Q_sphere : Q sphere = 4/15 := by
  apply value_at_sphere
  intro u
  simp only [qFamily, sphere_base, polar_sphere]
  simp [sphere]
  ring

theorem J_sphere : J sphere = 4/15 := by
  apply value_at_sphere
  intro u
  simp only [jFamily, sphere_base, polar_sphere]
  simp [sphere]

def safe (z : Axes) (u : ℂ) : Prop :=
  z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ fac z.1 u ≠ 0 ∧ fac z.2 u ≠ 0 ∧ fac (polar z) u ≠ 0

lemma safe_near : ∀ᶠ z in 𝓝 sphere, ∀ u ∈ rangeU, safe z u := by
  apply compactU.eventually_forall_of_forall_eventually (P := safe)
  intro u _
  have ha : ContinuousAt (fun w : Axes × ℂ => w.1.1) (sphere,u) := by fun_prop
  have hb : ContinuousAt (fun w : Axes × ℂ => w.1.2) (sphere,u) := by fun_prop
  have hx : ContinuousAt (fun w : Axes × ℂ => fac w.1.1 w.2) (sphere,u) := by
    unfold fac; fun_prop
  have hy : ContinuousAt (fun w : Axes × ℂ => fac w.1.2 w.2) (sphere,u) := by
    unfold fac; fun_prop
  have hz : ContinuousAt (fun w : Axes × ℂ => fac (polar w.1) w.2) (sphere,u) := by
    unfold fac polar
    fun_prop (disch := simp [sphere])
  filter_upwards [ha.eventually_ne (show sphere.1 ≠ 0 by simp [sphere]),
    hb.eventually_ne (show sphere.2 ≠ 0 by simp [sphere]),
    hx.eventually_ne (show fac sphere.1 u ≠ 0 by simp [sphere]),
    hy.eventually_ne (show fac sphere.2 u ≠ 0 by simp [sphere]),
    hz.eventually_ne (show fac (polar sphere) u ≠ 0 by simp)] with w h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

lemma base_swap (a b u : ℂ) : base ((b,a),u) = base ((a,b),u) := by
  simp only [base, block, polar, mul_comm b a, mul_comm (fac b u) (fac a u)]

set_option maxHeartbeats 800000 in
private lemma force_sub_algebra {a b c u : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : fac a u ≠ 0) (hb' : fac b u ≠ 0)
    (hc' : fac c u ≠ 0) :
    (u*b^2 / fac b u - u*c^2 / fac c u) / b -
      (u*a^2 / fac a u - u*c^2 / fac c u) / a =
      2*(b-a)*(u/2*((1-u-u*(a*b))/(fac a u * fac b u) + c^2/(a*b*fac c u))) := by
  field_simp
  unfold fac
  ring

lemma force_sub_identity {z : Axes} {u : ℂ} (h : safe z u) :
    forceFamily ((z.2,z.1),u) - forceFamily (z,u) = 2*(z.2-z.1)*qFamily (z,u) := by
  rcases z with ⟨a,b⟩
  rcases h with ⟨ha,hb,hx,hy,hz⟩
  simp only [forceFamily,qFamily,base_swap a b,show polar (b,a) = polar (a,b) by
    simp [polar,mul_comm]]
  rw [← sub_mul, force_sub_algebra ha hb hx hy hz]
  ring

theorem first_component :
    ∀ᶠ z in 𝓝 sphere, (cPhi z).1 = (z.2-z.1)^4 * Q z := by
  have hs : ∀ᶠ z in 𝓝 sphere, Integrable (liftWeight forceFamily z) mpos := by
    apply eventually_integrable
    intro u hu
    simpa only [Complex.ofReal_one,sphere] using
      ((force_analytic (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1) hu).contDiffAt
        (n := 1))
  have hsw : ContinuousAt (fun z : Axes => (z.2,z.1)) sphere := by fun_prop
  filter_upwards [hs,hsw.eventually hs,safe_near] with z hz hr h
  have he : cForce z.2 z.1 - cForce z.1 z.2 = 2*(z.2-z.1)*Q z := by
    unfold cForce Q integralFamily
    rw [← integral_sub hr hz, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [liftWeight,smul_eq_mul,← mul_sub,force_sub_identity (h _ (arg_mem (mem_Ioi.mp ht)))]
    ring
  simp only [cPhi,he]
  ring

private lemma diag_algebra {a c u : ℂ} (ha : a ≠ 0) (ha' : fac a u ≠ 0)
    (hc' : fac c u ≠ 0) :
    (u*a^2/fac a u-u*c^2/fac c u)/a =
      (a^2-c^2)/a * (u*(1-u)/(fac a u*fac c u)) := by
  field_simp
  unfold fac
  ring

theorem diagonal_component :
    ∀ᶠ m : ℂ in 𝓝 1, (cPhi (m,m)).2 = 8*(m^4-(m^2)⁻¹)*J (m,m) := by
  have ht : ContinuousAt (fun m : ℂ => (m,m)) 1 := by fun_prop
  filter_upwards [ht.eventually safe_near, eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with m h hm
  have he : cForce m m = (m^2-(polar (m,m))^2)/m * J (m,m) := by
    unfold cForce J integralFamily
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hpos
    rcases h _ (arg_mem (mem_Ioi.mp hpos)) with ⟨ha,_,hx,_,hz⟩
    simp only [liftWeight,smul_eq_mul,forceFamily,jFamily,diag_algebra ha hx hz]
    ring
  simp only [cPhi,he,polar]
  field_simp
  ring

end Ellipsoid.Germs
