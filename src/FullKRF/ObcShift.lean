import FullKRF.ObcPencil
import KRFRank.HolTraceGeneral

/-! # A strictly positive space form perturbation preserving the Kähler symmetries -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


/-- The additive space form has holomorphic sectional curvature 2δ. -/
def shifted (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (δ : ℝ) (x : M)
    (a b z w : TangentSpace I x) :=
  paperRm g x a b z w + complexSpaceTensor g J (2*δ) x a b z w

def mass (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    {x : M} (u v : TangentSpace I x) :=
  g.inner x u u * g.inner x v v + overlap g J u v

def test (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (α δ : ℝ)
    {x : M} (u v : TangentSpace I x) :=
  bisec (paperRm g x) (J x) u v + δ * mass g J u v + α * overlap g J u v

theorem shifted_eval (hk : IsKahler g J) (δ : ℝ) (u v : Vx) :
    bisec (shifted g J δ x) (j) u v =
      bisec (paperRm g x) (j) u v + δ * mass g J u v := by
  change bisec (paperRm g x) (j) u v +
    bisec (complexSpaceTensor g J (2*δ) x) (j) u v = _
  rw [space_bisec hk]
  unfold mass overlap
  ring

variable [CompleteSpace E] [T2Space M]

theorem shifted_hom (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (δ : ℝ)
    (x : M) (t : ℝ) (a b z w : TangentSpace I x) :
    shifted g J δ x (t • a) b z w = t * shifted g J δ x a b z w := by
  simp only [shifted,paperRm_smul g x,complexSpaceTensor,map_smul,smul_apply,smul_eq_mul]
  ring

variable [I.Boundaryless] [BoundarylessManifold I M]

theorem shifted_identities (hk : IsKahler g J) (δ : ℝ) (x : M) :
    KahlerIdentities (shifted g J δ x) (J x) := by
  have k := hk.identities x
  have s := space_identities hk (2*δ) x
  refine ⟨hk.square x,?_,?_,?_,?_,?_⟩
  · intro a b z w l
    unfold shifted
    rw [k.add,s.add]
    ring
  · intro a b z w
    unfold shifted
    rw [k.skew a b,s.skew a b]
    ring
  · intro a b z w
    unfold shifted
    rw [k.pair a b,s.pair a b]
  · intro a b z w
    unfold shifted
    linarith only [k.cyclic a b z w,s.cyclic a b z w]
  · intro a b z w
    unfold shifted
    rw [k.invariant,s.invariant]

theorem contact_of_test (hk : IsKahler g J)
    (h : ∀ a b : Vx, 0 ≤ test g J α δ a b) (hz : test g J α δ u v = 0) :
    Contact g J (shifted g J δ x) u v α := by
  refine ⟨hk,shifted_identities hk δ x,shifted_hom g J δ x,?_,?_⟩
  · intro a b
    rw [shifted_eval hk]
    exact h a b
  · rw [shifted_eval hk]
    exact hz

end AncientKRF.Paper.Orthogonal
end
