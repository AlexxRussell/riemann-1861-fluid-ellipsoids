module

public import Ellipsoids.ImageClosed
public import Ellipsoids.Jacobian

@[expose] public section

/-! Apply the continuation result to the integral map, without a regularity hypothesis. -/
noncomputable section
open Set Filter Topology
namespace Ellipsoid.Germs

theorem regular_at_solutions : regular := fun _ hx => jacobian_negative hx

theorem complex_inverse {x : Plane} (hx : x ∈ D) :
    invertibleGerm cPhi (realPair x) :=
  phi_inverse regular_at_solutions hx

/-- A complete second count. It uses the local calculation and a known shape.
It is independent of minimization and of the global segment comparison. -/
theorem real_continuation : BijOn phi D parameters :=
  count_by_continuation regular_at_solutions

end Ellipsoid.Germs

#print axioms Ellipsoid.R_dup
#print axioms Ellipsoid.joint_midpoint
#print axioms Ellipsoid.kernel_integrable
#print axioms Ellipsoid.minimum_exists
#print axioms Ellipsoid.jacobian_identity
#print axioms Ellipsoid.escape_bound
#print axioms Ellipsoid.Germs.real_cPhi
#print axioms Ellipsoid.Germs.Q_sphere
#print axioms Ellipsoid.Germs.diagonal_derivative
#print axioms Ellipsoid.Germs.normal_inverse
#print axioms Ellipsoid.Germs.normal_form
#print axioms Ellipsoid.Germs.four_local_branches
#print axioms Ellipsoid.Germs.ordered_near_sphere
#print axioms Ellipsoid.Germs.complex_inverse
#print axioms Ellipsoid.Germs.continuation_injective
#print axioms Ellipsoid.Germs.continuation_surjective
#print axioms Ellipsoid.Germs.real_continuation
#print axioms Ellipsoid.Germs.B_zero_order
#print axioms Ellipsoid.Germs.equal_axis_anchor
