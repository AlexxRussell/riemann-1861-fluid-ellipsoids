module

public import Ellipsoids

@[expose] public section

open Set MeasureTheory
noncomputable section

theorem fluid_ellipsoids_question_10 (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    let U : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.1 < x.2}
    let G : (ℝ × ℝ) → ℝ := fun x =>
      A / (x.2 - x.1)^2 + B / (x.2 + x.1)^2 -
        2 * ∫ t in Ioi (0 : ℝ), 1 / Real.sqrt ((t + x.1^2) * (t + x.2^2) *
          (t + ((x.1 * x.2)⁻¹)^2))
    (∃! x : ℝ × ℝ, x ∈ U ∧ HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) x) ∧
    ∀ x ∈ U, ContDiffAt ℝ 2 G x ∧
      (HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) x →
        G x < 0 ∧
        (∀ d : ℝ × ℝ, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) x d d) ∧
        ∀ y ∈ U, y ≠ x → G x < G y) := by
  exact Ellipsoid.riemann hA hB

theorem riemann_article_7_equations (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃! x : ℝ × ℝ,
      let a := x.1
      let b := x.2
      let c := (a*b)⁻¹
      let P := fun v : ℝ => ∫ t in Ioi (0:ℝ),
        (v^2-c^2)*t / (v * Real.sqrt ((a^2+t)*(b^2+t)*(c^2+t)) * (v^2+t) * (c^2+t))
      (0 < a ∧ a < b) ∧
        B/(b+a)^3 + A/(b-a)^3 = P b ∧ B/(b+a)^3 - A/(b-a)^3 = P a := by
  exact Proof.riemann_article_7_equations A B hA hB

theorem article9_both_chambers (ρ ε A B : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (hA : 0 < A) (hB : 0 ≤ B) :
    let G : (ℝ × ℝ) → ℝ := fun x =>
      let a := x.1
      let b := x.2
      let c := ρ^3 / (a*b)
      A/(a-b)^2 + B/(a+b)^2 - 2*ε*(Real.pi * ∫ t in Ioi (0:ℝ),
        1 / Real.sqrt ((1+t/a^2)*(1+t/b^2)*(1+t/c^2)))
    let inChamber := fun V : Set (ℝ × ℝ) =>
      (∃! x : ℝ × ℝ, x ∈ V ∧ HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) x) ∧
      ∀ x ∈ V, ContDiffAt ℝ 2 G x ∧
        (HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) x →
          G x < 0 ∧
          (∀ d : ℝ × ℝ, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) x d d) ∧
          ∀ y ∈ V, y ≠ x → G x < G y)
    inChamber {x | 0 < x.1 ∧ x.1 < x.2} ∧ inChamber {x | 0 < x.2 ∧ x.2 < x.1} := by
  exact Ellipsoid.article9_both hρ hε hA hB

#print axioms fluid_ellipsoids_question_10
#print axioms riemann_article_7_equations
#print axioms article9_both_chambers
