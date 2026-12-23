import FullKRF.LeafDirections
import FullKRF.LeafChain
import FullKRF.PointedHol

/-! # Rescale a fixed reference frame to the actual metric on a compact factor -/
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
open CurvatureTrace PointedFactor
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {m d : ℕ} {D : MarkedFactors G J m} {p : M} {i : Fin D.count}
  {A : PointedFactor.{u} d κ}


/-- The metric on the domain is fixed at scalar one. The geometric scale
of the target is retained in the curvature identity. -/
structure LeafFrame (A : PointedFactor.{u} d κ) (D : MarkedFactors G J m)
    (p : M) (i : Fin D.count) where
  L : Space d ≃ₗ[ℝ] Space (D.B i).d
  metric : ∀ v w, (D.B i).g.inner (D.proj i p) (L v) (L w) = A.unitForm v w
  curv : ∀ u v w, operator (D.B i).g (D.proj i p) (L u) (L v) (L w) =
    L (D.s i • A.curv u v w)
  complex : ∀ v, L (A.complex v) = D.K i (D.proj i p) (L v)

namespace LeafFrame

def make {k : ℕ} {c : ℝ} (h : ProductMarking J m c D) (hf : D.HasFlows b)
    (he : (D.B i).d = k) (U : A.Identification (MarkedFactors.factorAt h hf p i he)) :
    LeafFrame A D p i := by
  subst k
  let B := MarkedFactors.pointed h hf p i
  change A.Identification B at U
  have hm : B.unitMetric = scaleMetric (D.s i) (D.pos i) (D.B i).g :=
    MarkedFactors.unit_chart h hf p i
  have hr : B.curv = operator (D.B i).g (D.proj i p) := by
    change operator B.unitMetric B.p = _
    rw [B.unit_operator,show B.g = (D.B i).g from MarkedFactors.pointed_metric h hf p i]
    rfl
  let a := Real.sqrt (D.s i)
  have ha : 0 < a := Real.sqrt_pos.mpr (D.pos i)
  have hs : a * a = D.s i := Real.mul_self_sqrt (D.pos i).le
  let L := U.L.trans (LinearEquiv.smulOfNeZero ℝ (Space (D.B i).d) a ha.ne')
  refine ⟨L,?_,?_,?_⟩
  · intro v w
    rw [← U.metric]
    change (D.B i).g.inner (D.proj i p) (a • U.L v) (a • U.L w) =
      B.unitMetric.inner B.p (U.L v) (U.L w)
    rw [hm,scaleMetric_inner,map_smul,map_smul,smul_apply,
      smul_eq_mul,smul_eq_mul,← mul_assoc,hs]
    rfl
  · intro u v w
    change operator (D.B i).g (D.proj i p) (a • U.L u) (a • U.L v) (a • U.L w) =
      a • U.L (D.s i • A.curv u v w)
    rw [← hr]
    simp only [map_smul,LinearMap.smul_apply,U.curvature,smul_smul,hs]
    rfl
  · intro v
    change a • U.L (A.complex v) = B.complex (a • U.L v)
    rw [U.hol,map_smul]

end LeafFrame

end Paper
end AncientKRF
end
