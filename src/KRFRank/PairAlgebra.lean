import KRFRank.NullPair
import KRFRank.OperatorNormalizer
import KRFRank.AlgebraCriterion

/-! # Complex-linear endomorphisms annihilating the zero bisections -/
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

def pairAnnihilator (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) :
    Submodule ℝ (TangentSpace I x →L[ℝ] TangentSpace I x) where
  carrier := {A | (∀ z, A (J x z) = J x (A z)) ∧
    ∀ u v, bisec (paperRm g x) (J x) u v = 0 → g.inner x v (A u) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A C ⟨ha,h₁⟩ ⟨hc,h₂⟩
    exact ⟨fun z => by simp [ha,hc],fun u v h => by simp [h₁ u v h,h₂ u v h]⟩
  smul_mem' := by
    rintro t A ⟨ha,h₁⟩
    exact ⟨fun z => by simp [ha],fun u v h => by simp [h₁ u v h]⟩

def pairAlgebra (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) :=
  normalPart (pairAnnihilator g J x)

omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
theorem annihilator_complex (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) :
    ComplexLinear (pairAnnihilator g J x) (J x).toContinuousLinearMap :=
  fun _ ha => ha.1

omit [BoundarylessManifold I M] in
theorem annihilator_turn (hk : IsKahler g J) (x : M) :
    ∀ A ∈ pairAnnihilator g J x, (J x).toContinuousLinearMap * A ∈ pairAnnihilator g J x := by
  intro A ha
  refine ⟨fun z => congrArg (J x) (ha.1 z),?_⟩
  intro u v h
  change g.inner x v (J x (A u)) = 0
  have he := ha.2 u (J x v) (((hk.identities x).b_J_right u v).trans h)
  have ho := hk.orthogonal x (J x v) (A u)
  rw [hk.square,map_neg,neg_apply,he] at ho
  exact neg_eq_zero.mp ho

omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
theorem annihilator_bracket {A C : EndX} (ha : A ∈ pairAnnihilator g J x)
    (hc : C ∈ pairAnnihilator g J x)
    (h : ∀ u v, bisec T (j) u v = 0 → g.inner x v (A (C u)) = g.inner x v (C (A u))) :
    A*C-C*A ∈ pairAnnihilator g J x := by
  constructor
  · intro z
    change A (C (j z)) - C (A (j z)) = j (A (C z) - C (A z))
    rw [hc.1,ha.1,ha.1,hc.1,map_sub]
  intro u v hn
  change g.inner x v (A (C u) - C (A u)) = 0
  rw [map_sub,h u v hn,sub_self]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M} {t : ℝ}

theorem curvature_annihilates (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (x : M) (a b : TangentSpace I x) :
    curvatureAction (hk t ht.le) x a b ∈ pairAnnihilator (F.S.metric t) J x := by
  refine ⟨(kahler_raised ((hk t ht.le).identities x) (paperRm_smul (F.S.metric t) x)
    (hk t ht.le)).commute a b,?_⟩
  intro u v hn
  rw [curvatureAction_inner]
  exact ((null_pair hk hb ht).mp hn a b).1


end AncientKRF.TwoPlanes
end
