import KRFRank.JetVanish
import KRFRank.KahlerOperator
import KRFRank.DerivativeKahler
import DifferentialGeometry.Geometry.Metric.Duality

/-! # Raising a Kähler tensor to a family of skew-adjoint operators -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

open Holonomy
open DifferentialGeometry.Geometry.Metric
local notation "Vx" => TangentSpace I x
local notation "EndX" => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Jx" => LinearMap.toContinuousLinearMap (J x)
variable {U : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ}

def raisedAction (g : SmoothRiemannianMetric I M) (h : KahlerIdentities U (j))
    (hom : ∀ (r : ℝ) a b c d, U (r • a) b c d = r * U a b c d)
    (a b : Vx) : EndX :=
  let B : Vx →ₗ[ℝ] Vx →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun z w => U z w a b)
      (fun _ _ _ => h.add _ _ _ _ _) (fun _ _ _ => hom _ _ _ _ _)
      (fun _ _ _ => h.add₂ _ _ _ _ _) (fun _ _ _ => h.smul_second hom _ _ _ _ _)
  ((metricFlatMap g x).symm.toLinearMap.comp B).toContinuousLinearMap

omit [CompleteSpace E] [BoundarylessManifold I M] [T2Space M] [I.Boundaryless]
variable (h : KahlerIdentities U (J x))
    (hom : ∀ (r : ℝ) a b c d, U (r • a) b c d = r * U a b c d)

theorem inner_raised (a b z w : Vx) : g.inner x w (raisedAction g h hom a b z) = U a b z w := by
  unfold raisedAction
  dsimp only [LinearMap.coe_toContinuousLinearMap',LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [g.symm,metricFlatMap_apply_symm]
  exact h.pair z w a b

theorem skew_raised (a b z w : Vx) : g.inner x w (raisedAction g h hom a b z) =
    -g.inner x z (raisedAction g h hom a b w) := by
  rw [inner_raised,inner_raised,h.pair a b z w,h.skew z w,h.pair w z]

theorem kahler_raised (hk : IsKahler g J) :
    KahlerAction Jx (raisedAction g h hom) := by
  refine ⟨hk.square x,?_,?_,?_,?_,?_⟩
  · intro a b
    ext z
    apply inner_ext g
    intro w
    rw [neg_apply,map_neg,inner_raised,inner_raised,h.skew]
  · intro a b
    ext z
    apply inner_ext g
    intro w
    rw [inner_raised,inner_raised]
    exact h.exchange b a z w
  · intro a b
    ext z
    apply inner_ext g
    intro w
    rw [inner_raised,inner_raised]
    exact h.invariant a b z w
  · intro a b z
    apply inner_ext g
    intro w
    have hh := hk.orthogonal x (j w) (raisedAction g h hom a b z)
    rw [hk.square,map_neg,neg_apply,inner_raised] at hh
    change g.inner x w (raisedAction g h hom a b (j z)) = g.inner x w (j _)
    rw [inner_raised,h.moveJ_last]
    linarith only [hh]
  · intro a b z
    apply inner_ext g
    intro w
    rw [map_add,map_add,map_zero,inner_raised,inner_raised,inner_raised,h.cyclic]

theorem kahler_metric (hk : IsKahler g J) (x : M) :
    Holonomy.Hermitian (g.inner x) (J x).toContinuousLinearMap :=
  ⟨g.symm x,g.pos x,hk.square x,hk.orthogonal x⟩

end AncientKRF.TwoPlanes
end
