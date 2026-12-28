module

public import Ellipsoids.MapCheck
public import Ellipsoids.ComplexCheck

@[expose] public section

/-!
Independent check of the two equations as printed in Question 10.
In particular the same radical occurs in both, with the plus sign at b.
-/
noncomputable section
open Set MeasureTheory Filter Topology

namespace Ellipsoid

def article7 (a b x : ℝ) :=
  let c := (a*b)⁻¹
  ∫ t in Ioi (0:ℝ), (x^2-c^2)*t /
    (x * Real.sqrt ((a^2+t)*(b^2+t)*(c^2+t)) * (x^2+t) * (c^2+t))

lemma article7_left {a : ℝ} (ha : 0 < a) (b : ℝ) : article7 a b a = force a b := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [partialDensity_identity ha (mem_Ioi.mp ht)]
  simp only [density,kernel,add_comm t,div_eq_mul_inv,mul_inv_rev]
  ring

lemma article7_right {b : ℝ} (hb : 0 < b) (a : ℝ) : article7 a b b = force b a := by
  rw [← article7_left hb]
  simp only [article7,mul_comm a b,mul_comm (a^2+_) (b^2+_)]

def equations (A B : ℝ) (x : Plane) : Prop :=
  B/(x.2+x.1)^3 + A/(x.2-x.1)^3 = article7 x.1 x.2 x.2 ∧
  B/(x.2+x.1)^3 - A/(x.2-x.1)^3 = article7 x.1 x.2 x.1

lemma article7_stationary (A B : ℝ) {x : Plane} (hx : x ∈ U) :
    equations A B x ↔ stationary A B x := by
  have he := (smooth_energy analysisLaws A B hx).differentiableAt (by norm_num)
  have hs : stationary A B x ↔ fderiv ℝ (energy A B) x = 0 :=
    ⟨fun h => h.fderiv, fun h => by unfold stationary; rw [← h]; exact he.hasFDerivAt⟩
  rw [equations, article7_right (hx.1.trans hx.2),article7_left hx.1,hs,
    clm_eq_zero,(gradient hx he).1,(gradient hx he).2]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem all_orderings :
    (∃ x ∈ D, (x.1*x.2)⁻¹ < x.1) ∧ (∃ x ∈ D, (x.1*x.2)⁻¹ = x.1) ∧
    (∃ x ∈ D, x.1 < (x.1*x.2)⁻¹ ∧ (x.1*x.2)⁻¹ < x.2) := by
  have he := Germs.equal_axis_anchor
  have hs : 0 < (phi (1/2,4)).2 := by
    have ha : 0 < (1/2:ℝ) := by norm_num
    have hb : 0 < (4:ℝ) := by norm_num
    have hf : 0 < force 4 (1/2) :=
      (force_sign hb ha (z := 1/2) (by norm_num)).1.mpr (by norm_num)
    have hz : force (1/2) 4 = 0 := by
      rw [force_radial ha (z := 1/2) (by norm_num),sub_self,zero_div,zero_mul]
    simp only [phi,hz,add_zero]
    norm_num
    positivity
  have hn : ∀ᶠ a : ℝ in 𝓝 (1/2), (a,4) ∈ D := by
    have hc : ContinuousAt (fun a : ℝ => (a,(4:ℝ))) (1/2) := by fun_prop
    have hp := (Germs.phi_smooth he.1.1 (he.1.1.trans he.1.2)).continuousAt.comp
      (f := fun a : ℝ => (a,(4:ℝ))) (x := (1/2:ℝ)) hc
    filter_upwards [hc.eventually (open_U.eventually_mem he.1),
      hp.fst.eventually (lt_mem_nhds he.2.1),hp.snd.eventually (lt_mem_nhds hs)] with a ha h1 h2
    exact ⟨ha,h1,h2.le⟩
  obtain ⟨a,ha,ha'⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s := Ioi (1/2)))).and
    self_mem_nhdsWithin).exists
  have ha0 : 0 < a := ha.1.1
  have ha1 : 1/2 < a := ha'
  have hh : (a*4)⁻¹ < a := by
    rw [← one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨x,hx,hq⟩ := Germs.real_continuation.2.2
    (show ((1,0) : Plane) ∈ parameters by norm_num [parameters])
  exact ⟨⟨(a,4),ha,hh⟩,⟨(1/2,4),he,by norm_num⟩,
    ⟨x,hx,Germs.B_zero_order hx (congrArg Prod.snd hq)⟩⟩

end Ellipsoid

theorem Proof.riemann_article_7_equations (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃! x : ℝ × ℝ,
      let a := x.1
      let b := x.2
      let c := (a*b)⁻¹
      let P := fun v : ℝ => ∫ t in Ioi (0:ℝ),
        (v^2-c^2)*t / (v * Real.sqrt ((a^2+t)*(b^2+t)*(c^2+t)) * (v^2+t) * (c^2+t))
      (0 < a ∧ a < b) ∧
        B/(b+a)^3 + A/(b-a)^3 = P b ∧ B/(b+a)^3 - A/(b-a)^3 = P a := by
  change ∃! x, x ∈ Ellipsoid.U ∧ Ellipsoid.equations A B x
  obtain ⟨x,⟨hx,hs⟩,hu⟩ := (Ellipsoid.riemann hA hB).1
  refine ⟨x,⟨hx,(Ellipsoid.article7_stationary A B hx).mpr hs⟩,?_⟩
  rintro y ⟨hy,he⟩
  exact hu y ⟨hy,(Ellipsoid.article7_stationary A B hy).mp he⟩

#print axioms Proof.riemann_article_7_equations
#print axioms Ellipsoid.all_orderings
