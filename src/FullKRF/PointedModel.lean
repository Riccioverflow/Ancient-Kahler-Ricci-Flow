import FullKRF.ModelSolution
import FullKRF.FlowPointed
import FullKRF.FlowEndpoint

/-! # From an arbitrary sequence in N(m,κ) to a pointed limit in N(m,κ) -/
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


variable {m : ℕ}

structure PointedModel (n m : ℕ) (κ : ℝ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [smooth : IsManifold (𝓡 n) ∞ X]
  [sep : T2Space X]
  [sigma : SigmaCompactSpace X]
  H : SmoothRiemannianMetric (𝓡 n) X
  J : TangentJ (𝓡 n) X
  model : InKahlerModels H J m κ
  p : X

attribute [instance] PointedModel.top PointedModel.charts PointedModel.smooth
  PointedModel.sep PointedModel.sigma

namespace PointedModel
variable (Q : ℕ → PointedModel.{u} n m κ)

def sequence : KahlerSequence.{u} n κ where
  M i := (Q i).X
  conn i := (Q i).model.connected
  tb i := by
    let : IsManifold (𝓡 n) 1 (Q i).X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
    infer_instance
  J i := (Q i).J
  flow i := (Q i).model.canonical.choose
  point i := (Q i).p
  data i := by
    have h := (Q i).model.canonical.choose_spec.2.1
    exact ⟨h.kahler,h.bk,h.nc⟩
  upper i s hs y _ := ((Q i).model.canonical.choose_spec.2.2 s hs.2 y).1.trans (by norm_num)

theorem initial (i : ℕ) : ((sequence Q).flow i).S.metric 0 = (Q i).H :=
  (Q i).model.canonical.choose_spec.1

theorem nonzero (P : PointedModel.{u} n m κ) : NeZero n :=
  ⟨by rw [P.model.dim]; have := P.model.min_dim; omega⟩

variable (c : FlowExtraction (sequence Q))

theorem scalar (x : c.P.M) : c.S.scalar 0 x = 1 := by
  have h := c.scalar_converges (le_refl 0) x
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
  intro i
  change 1 = metricScalarAt (((sequence Q).flow (c.index i)).S.metric 0) (c.map i x)
  rw [initial]
  exact ((Q (c.index i)).model.1 _).symm

theorem limit_mem : InKahlerModels (c.S.metric 0) c.complex m κ := by
  let : NeZero n := (Q 0).nonzero
  let : ConnectedSpace c.P.M := c.connected
  let : NoncompactSpace c.P.M := c.noncompact (fun i => (Q i).model.noncompact)
  exact c.data.model_of_normalized (Q 0).model.dim (scalar Q c c.P.basepoint)

def limit : PointedModel.{u} n m κ where
  X := c.P.M
  H := c.S.metric 0
  J := c.complex
  model := limit_mem Q c
  p := c.P.basepoint

end PointedModel

end Paper
end AncientKRF
end
