import KRFExperiment.Complex
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric.Defs
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartRiemannTensor
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-!
# From a parallel complex structure to Kähler curvature identities

Work directly on a smooth real manifold. A Kähler structure is specified by
a parallel orthogonal tangent endomorphism squaring to minus the identity.
The commutation of curvature with J is a conclusion of parallelism.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

abbrev TangentJ (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] := (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x

/-- Smoothness is expressed through the action on smooth vector fields.
The Leibniz condition is ∇_u(JY) = J(∇_u Y). -/
structure IsKahler (g : SmoothRiemannianMetric I M) (J : TangentJ I M) : Prop where
  square : ∀ x v, J x (J x v) = -v
  orthogonal : ∀ x u v, g.inner x (J x u) (J x v) = g.inner x u v
  smooth : ∀ (Y : ∀ x : M, TangentSpace I x),
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) →
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (fun x => J x (Y x)))
  parallel : ∀ (Y : ∀ x : M, TangentSpace I x),
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) → ∀ x u,
      (leviCivitaConnection g).toFun (fun y => J y (Y y)) x u =
        J x ((leviCivitaConnection g).toFun Y x u)

/-- The paper uses the sign where T(X,Y,X,Y) is the sectional numerator. -/
def paperRm (g : SmoothRiemannianMetric I M) (x : M)
    (u v z w : TangentSpace I x) : ℝ :=
  -metricRm04StandardAt g x u v z w

def BKAt (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) : Prop :=
  ComplexBK (paperRm g x) (J x)

variable {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

omit [I.Boundaryless] in
theorem IsKahler.commute (h : IsKahler g J) (x : M) (u v z : TangentSpace I x) :
    riemannOp (leviCivitaConnection g) x u v (J x z) =
    J x (riemannOp (leviCivitaConnection g) x u v z) := by
  let D := leviCivitaConnection g
  have : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative g
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Z,hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x z
  subst u; subst v; subst z
  change riemannOp D x (X x) (Y x) ((fun t => J t (Z t)) x) =
    J x (riemannOp D x (X x) (Y x) (Z x))
  rw [riemannOp_apply_smooth D X.contMDiff Y.contMDiff (h.smooth Z Z.contMDiff),
      riemannOp_apply_smooth D X.contMDiff Y.contMDiff Z.contMDiff,
      riemannSec_def, riemannSec_def]
  have commuteField (W : ∀ t : M, TangentSpace I t) :
      covApply D W (fun t => J t (Z t)) = fun t => J t (covApply D W Z t) :=
    funext fun t => h.parallel Z Z.contMDiff t (W t)
  rw [commuteField Y, commuteField X]
  have hYZ := covApply_contMDiff D Y.contMDiff Z.contMDiff
  have hXZ := covApply_contMDiff D X.contMDiff Z.contMDiff
  dsimp only [D] at *
  rw [h.parallel _ hYZ, h.parallel _ hXZ, h.parallel Z Z.contMDiff, map_sub, map_sub]

theorem IsKahler.identities (h : IsKahler g J) (x : M) :
    KahlerIdentities (paperRm g x) (J x) := by
  have A := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  refine ⟨h.square x, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v w y z
    exact (congrArg Neg.neg (A.add_left u v w y z)).trans (by
      change -(metricRm04StandardAt g x u w y z + metricRm04StandardAt g x v w y z) =
        -metricRm04StandardAt g x u w y z + -metricRm04StandardAt g x v w y z
      ring)
  · intro u v z w
    exact congrArg Neg.neg (A.anti_first u v z w)
  · intro u v z w
    exact congrArg Neg.neg (A.pair_swap u v z w)
  · intro u v z w
    have b : metricRm04StandardAt g x u v z w + metricRm04StandardAt g x v z u w +
        metricRm04StandardAt g x z u v w = 0 := A.bianchi u v z w
    unfold paperRm
    linarith
  · intro u v z w
    have s (a b : TangentSpace I x) :
        metricRm04StandardAt g x a b z w = metricRm04StandardAt g x z w a b :=
      A.pair_swap a b z w
    unfold paperRm
    rw [s, s u v, eq_inner_riem, eq_inner_riem, h.commute, h.orthogonal]

end AncientKRF
end
