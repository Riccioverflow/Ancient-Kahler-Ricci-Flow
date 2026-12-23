import FullKRF.PicIrreducibleTransport
import FullKRF.ParallelDirection

/-! # Global parallel curvature from one real zero plane and irreducibility at one point -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Symmetry
namespace Jacobi
variable [ConnectedSpace M] [NeZero n]

def RealNull (G : SmoothRiemannianMetric Iₙ M) (x : M) : Prop :=
  ∃ a b : TangentSpace Iₙ x, 0 < G.inner x a a * G.inner x b b - G.inner x a b ^ 2 ∧
    paperRm G x a b a b = 0

theorem parallel_of_irreducible (hc : RiemannianMetricComplete G)
    (hp : ParallelNull G) (hx : NullAlgebra G x) (hi : IrreducibleAt G x)
    (hd : n ≠ 2) (hr : ∀ y, RestrictedAction G y) : ParallelCurvature G := by
  intro y
  obtain ⟨A,ha⟩ := hp.between hc x y
  exact (hr y).parallel (hi.transfer hx ha) hd

theorem real_null_everywhere {z : M} (hc : RiemannianMetricComplete G)
    (hp : ParallelNull G) (hz : RealNull G z) (y : M) : RealNull G y := by
  obtain ⟨a,b,hg,he⟩ := hz
  obtain ⟨A,ha⟩ := hp.between hc z y
  refine ⟨A a,A b,?_,(ha.real a b).mpr he⟩
  rwa [ha.metric,ha.metric,ha.metric]

theorem flow_parallel_of_real_null {z : M} (h : WeakPIC2 F) (ht : t < 0)
    (hi : IrreducibleAt (gₜ) x) (hd : n ≠ 2) (hz : RealNull (gₜ) z) :
    ParallelCurvature (gₜ) := by
  have hp : ParallelNull (gₜ) := by
    intro γ hγ b hb
    exact flow_parallel_null h ht hγ hb
  apply parallel_of_irreducible (F.complete t ht.le) hp (flow_algebra h ht x) hi hd
  intro y
  obtain ⟨a,b,hg,he⟩ := real_null_everywhere (F.complete t ht.le) hp hz y
  exact flow_restricted h ht he hg

theorem shrinker_parallel_of_real_null {z : M} {f : C^∞⟮Iₙ,M;ℝ⟯}
    (h : RicciShrinker G f) (hq : ∀ y, PIC2 (paperRm G y))
    (hi : IrreducibleAt G x) (hd : n ≠ 2) (hz : RealNull G z) :
    ParallelCurvature G := by
  have hp : ParallelNull G := by
    intro γ hγ b hb
    exact shrinker_parallel_null h hq hγ hb
  apply parallel_of_irreducible h.complete hp (shrinker_algebra h hq x) hi hd
  intro y
  obtain ⟨a,b,hg,he⟩ := real_null_everywhere h.complete hp hz y
  exact shrinker_restricted h hq he hg

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
