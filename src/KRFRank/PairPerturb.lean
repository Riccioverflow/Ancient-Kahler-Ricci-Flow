import KRFRank.PairPenalty
import KRFRank.BisectionScale
import KRFRank.PairOrthogonal

/-! # Vertical lower bound at a contact of the bisectional curvature with a bilinear form -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "Vx" => TangentSpace I x
local notation "T" => paperRm g x
local notation "j" => J x
variable {P : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {C δ η : ℝ}

def PairLower (g : SmoothRiemannianMetric I M) (J : TangentJ I M) {x : M}
    (u v : TangentSpace I x) (P : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (δ : ℝ) : Prop :=
  ∀ a b, bisec (paperRm g x) (J x) u v * weight g x a b ^ 2 +
    δ * weight g x a b * (P a b - P u v * weight g x a b) ≤ bisec (paperRm g x) (J x) a b

def VerticalBound (g : SmoothRiemannianMetric I M) (J : TangentJ I M) {x : M}
    (u v : TangentSpace I x) (η : ℝ) : Prop :=
  ∀ a b, -η * weight g x a b ≤ vertical (paperRm g x) (J x) u v a b

omit [BoundarylessManifold I M] in
theorem PairLower.vertical_bound (h : PairLower g J u v P δ) (hk : IsKahler g J)
    (hb : NonnegBK T (j)) (hu : weight g x u v = 1)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hP : ∀ a b, |P a b| ≤ C * weight g x a b) :
    VerticalBound g J u v (18*C*δ) := by
  intro a b
  let d := 2 * (g.inner x u a + g.inner x v b)
  let m := P u b + P a v
  have hw (t : ℝ) : weight g x (t • u+a) (t • v+b) = t^2 + t*d + weight g x a b := by
    unfold weight at hu ⊢
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,g.symm x a u,g.symm x b v,d]
    linarith only [congrArg (fun z => t^2*z) hu]
  have hp (t : ℝ) : P (t • u+a) (t • v+b) = t^2*P u v + t*m + P a b := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,m]
    ring
  have h₁ := (abs_le.mp (hP u v)).2
  rw [hu,mul_one] at h₁
  have h₂ := (abs_le.mp (hP (d • u+a) (d • v+b))).1
  rw [hw,hp,← neg_mul] at h₂
  refine pair_penalty (k := bisec T (j) a b) (hb u v) hδ hC h₁
    (fun t => (weight_nonneg g x _ _).trans_eq (hw t)) h₂ ?_
  intro t
  have he := add_le_add (h (t • u+a) (t • v+b)) (h ((-t) • u+a) ((-t) • v+b))
  rw [hw,hw,hp,hp,(hk.identities x).scale_pencil (paperRm_smul g x)] at he
  exact he

end AncientKRF.TwoPlanes
end
