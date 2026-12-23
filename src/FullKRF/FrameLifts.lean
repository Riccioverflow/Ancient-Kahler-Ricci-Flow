import FullKRF.LeafFrame

/-! # Projection, inclusion and mixed curvature identities in fixed frames -/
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


namespace LeafFrame
section
omit [SigmaCompactSpace M]
variable (U : LeafFrame A D p i)

def lift : Space d →ₗ[ℝ] Space n := ((D.B i).inc p).comp U.L.toLinearMap
def proj : Space n →ₗ[ℝ] Space d := U.L.symm.toLinearMap.comp ((D.B i).pr p)

omit [T2Space M] in
theorem eval (v : Space n) : U.L (U.proj v) = (D.B i).pr p v :=
  U.L.apply_symm_apply _

omit [T2Space M] in
theorem left (v : Space d) : U.proj (U.lift v) = v := by
  apply U.L.injective
  rw [U.eval]
  exact (D.B i).pr_inc p _

theorem adjoint (v : Space d) (w : Space n) :
    G.inner p (U.lift v) w = A.unitForm v (U.proj w) := by
  rw [← U.metric,U.eval]
  exact (D.B i).adjoint _ _ _

theorem iso (v w : Space d) : G.inner p (U.lift v) (U.lift w) = A.unitForm v w := by
  rw [U.adjoint,U.left]

omit [T2Space M] in
theorem part (v w : Space n) :
    A.unitForm (U.proj v) (U.proj w) = D.part i p v w := by
  rw [← U.metric,U.eval,U.eval,MarkedFactors.part,D.deriv_proj,D.deriv_proj]

theorem contract (v : Space n) : A.unitForm (U.proj v) (U.proj v) ≤ G.inner p v v := by
  rw [← U.metric,U.eval]
  exact (D.B i).contract _ _

theorem projection (v w z : Space n) :
    U.proj (operator G p v w z) = D.s i • A.curv (U.proj v) (U.proj w) (U.proj z) := by
  apply U.L.injective
  rw [U.eval,← U.curv,U.eval,U.eval,U.eval,(D.B i).pr_curv]
  rfl

theorem inclusion (v w : Space n) (z : Space d) :
    operator G p v w (U.lift z) = U.lift (D.s i • A.curv (U.proj v) (U.proj w) z) := by
  change operator G p v w ((D.B i).inc p (U.L z)) = (D.B i).inc p (U.L _)
  rw [(D.B i).inc_curv,← U.curv,U.eval,U.eval]
  rfl

end
variable (U : LeafFrame A D p i)
theorem proj_J (h : ProductMarking J m b D) (v : Space n) :
    U.proj (J p v) = A.complex (U.proj v) := by
  apply U.L.injective
  rw [U.eval,U.complex,U.eval,h.pr_complex]

omit [T2Space M] [SigmaCompactSpace M] in
theorem lift_J (v : Space d) : U.lift (A.complex v) = J p (U.lift v) := by
  change (D.B i).inc p (U.L (A.complex v)) = J p ((D.B i).inc p (U.L v))
  rw [U.complex]
  exact D.inc_complex _ _ _

theorem mixed {l : ℕ} {C : PointedFactor.{u} l b} {j : Fin D.count} (V : LeafFrame C D p j)
    (h : ProductMarking J m s D) (hne : i ≠ j) (v : Space d) (w : Space l) (z : Space n) :
    operator G p (U.lift v) (V.lift w) z = 0 :=
  (D.B i).cross_zero p _ _ _ (h.orthogonal _ j i hne.symm (V.L w))

end LeafFrame

end Paper
end AncientKRF
end
