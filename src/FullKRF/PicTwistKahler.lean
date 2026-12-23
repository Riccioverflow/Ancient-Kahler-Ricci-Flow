import FullKRF.PicParallelOrth
import FullKRF.PicTwistParallel
import FullKRF.PicNullEverywhere

/-! # Global Kähler structure from a compatible complex plane on a compact four-manifold -/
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

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

variable [SimplyConnectedSpace M] [CompactSpace M]

theorem kahler_of_twist (hc : RiemannianMetricComplete G)
    (hp : ParallelNull G) (hr : AllNullRows G)
    (ha : ∀ y, ComplexStructure.Positive (paperRm G y)) (hd : 3 ≤ n)
    (hP : Twist G (x := x) P) :
    ∃ J, IsKahler G J ∧ J x = P.toLinearMap := by
  let : NeZero n := ⟨by omega⟩
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Eₙ M
  have hu := hr.unique ha hd
  have hn (y : M) : ∃ Q, Twist G (x := y) Q := by
    obtain ⟨A,hA⟩ := hp.between hc x y
    exact ⟨_,hP.transport hA⟩
  obtain ⟨L,hL,hx⟩ := twist_field hp hu hn hP
  let J : TangentJ Iₙ M := fun y => (L y).toLinearMap
  have he : ParallelEnd G J :=
    parallel_end_of_tensor hL.tensor hL.value (hL.parallel_tensor hp hu) (hL.action hp)
  refine ⟨J,⟨fun y => (hL.twist y).square,?_,he.smooth,he.parallel⟩,?_⟩
  · intro y
    exact he.orthogonal (hL.twist y).square ((hL.twist y).compatible hr) (ha y)
  unfold J
  rw [hx]

theorem kahler_of_null_four (hc : RiemannianMetricComplete G)
    (hp : ParallelNull G) (hr : AllNullRows G)
    (hw : ∀ y, PIC2 (paperRm G y)) (ha : HasPositiveSectionalCurvature G)
    (hd : n = 4) (hu : Balanced G u v) (hz : sec G u v = 0) :
    ∃ J, IsKahler G J := by
  have hs := positive_rows hw ha
  obtain ⟨P,hP⟩ := hr.seed (hs x) hd hu hz
  obtain ⟨J,hJ,_⟩ := kahler_of_twist hc hp hr hs (by omega) hP
  exact ⟨J,hJ⟩

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
