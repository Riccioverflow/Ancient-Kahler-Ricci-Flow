import FullKRF.WholeLimit
import FullKRF.PointedFactor

/-! # The two possible limits of irreducible model factors -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


open TwoPlanes Whole

structure FactorLimit (n : ℕ) (κ : ℝ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [smooth : IsManifold (𝓡 n) ∞ X]
  [sep : T2Space X]
  [sigma : SigmaCompactSpace X]
  [conn : ConnectedSpace X]
  F : AncientFlow (𝓡 n) X
  J : TangentJ (𝓡 n) X
  sol : F.KappaSolution J κ
  p : X
  einstein : Einstein (F.S.metric 0) (F.S.scalar 0 p / n)
  shape : (F.S.scalar 0 p = 0 ∧ ComplexEuclidean F J p) ∨
    (0 < F.S.scalar 0 p ∧ CompactSpace X ∧ SimplyConnectedSpace X ∧
      CompactHermitianSymmetric F J)

attribute [instance] FactorLimit.top FactorLimit.charts FactorLimit.smooth
  FactorLimit.sep FactorLimit.sigma FactorLimit.conn

abbrev FactorLimit.g (P : FactorLimit.{u} n κ) := P.F.S.metric 0
abbrev FactorLimit.scalar (P : FactorLimit.{u} n κ) := P.F.S.scalar 0 P.p

theorem FactorLimit.compact (P : FactorLimit.{u} n κ) (hp : 0 < P.scalar) :
    CompactSpace P.X := (P.shape.resolve_left (fun h => hp.ne' h.1)).2.1

namespace PointedFactor

variable (Q : ℕ → PointedFactor.{u} n κ) (c : FlowExtraction (sequence Q))

def limit : FactorLimit.{u} n κ := by
  let : NeZero n := (Q 0).nz
  let : ConnectedSpace c.P.M := c.connected
  refine { X := c.P.M, F := c.ancient, J := c.complex, p := c.P.basepoint,
           sol := c.solution, einstein := c.einstein (fun i => (Q i).einstein), shape := ?_ }
  rcases (c.solution.curvature (le_refl 0) c.P.basepoint).1.eq_or_lt with h | h
  · exact Or.inl ⟨h.symm,c.euclidean h.symm _⟩
  · let hc : CompactSpace c.P.M := c.compact (fun i => (Q i).einstein) (Q 0).lower h
    exact Or.inr ⟨h,hc,c.solution.simply_of_compact,c.solution.theorem_3_3_compact⟩

theorem tendsto_scalar :
    Tendsto (fun i => (Q (c.index i)).scalar) atTop (𝓝 (limit Q c).scalar) := by
  have h := c.scalar_converges (le_refl 0) c.P.basepoint
  exact h.congr' (Eventually.of_forall (fun i => by rw [c.center]; rfl))

end PointedFactor

end Paper
end AncientKRF
end
