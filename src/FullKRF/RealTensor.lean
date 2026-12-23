import FullKRF.RicciTraceBound
import FullKRF.RealModuli
import FullKRF.UnitaryRigidity
import KRFRank.NablaCriterion

/-! # The symmetric Einstein tensor attached to a pointed compact real factor -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open Symmetry CurvatureTrace Rigidity
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
omit [SigmaCompactSpace M]

theorem GlobalSymmetry.parallel (h : GlobalSymmetry G) : ParallelCurvature G := by
  intro p
  obtain ⟨s,hp,_,hd,hg⟩ := h p
  have hr : Reflection G p s := ⟨hp,hd,hg⟩
  exact hr.odd_derivative (k := 1) (by decide)

local notation "En" => EuclideanSpace ℝ (Fin n)

def metricForm (G : SmoothRiemannianMetric (𝓡 n) M) (x : M) : LinearMap.BilinForm ℝ En :=
  (G.inner x).toBilinForm

omit [T2Space M] in
theorem metricForm_symm (G : SmoothRiemannianMetric (𝓡 n) M) (x : M) :
    LinearMap.IsSymm (metricForm G x) := ⟨fun a b => G.symm x a b⟩

theorem RealFactor.tensor (A : RealFactor.{u} n) (x : A.X) :
    SymmetricData (metricForm A.g x) (operator A.g x : Operator En) (1/2) := by
  refine ⟨⟨skew A.g x,anti A.g x,cyclic A.g x⟩,invariant A.symm.parallel,?_⟩
  intro a b
  exact (trace_ricEnd A.g x a b).trans (A.einstein x a b)

end Paper
end AncientKRF
end
