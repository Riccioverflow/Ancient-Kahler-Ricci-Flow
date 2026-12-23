import FullKRF.TangentOperator
import FullKRF.PicRealNull
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Testing an equality in a tangent space on joint eigenspaces -/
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

open CurvatureTrace
omit [SigmaCompactSpace M]
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
local notation "Rₓ" => CurvatureTrace.operator G x
variable {A B : Module.End ℝ (TangentSpace (𝓡 n) x)}
namespace Jacobi

def Self (G : SmoothRiemannianMetric Iₙ M) (A : Endₓ) :=
  ∀ u v : Tx, G.inner x (A u) v = G.inner x u (A v)

omit [T2Space M] in
theorem joint (ha : Self G A) (hb : Self G B) (hab : Commute A B)
    {u v : Tx} (h : ∀ (a b : ℝ) (w : Tx), A w = a • w → B w = b • w →
      G.inner x u w = G.inner x v w) : u = v := by
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := Iₙ) G x).metric
  let : InnerProductSpace.Core Real Tx := D.toCore
  let : NormedAddCommGroup Tx :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real Tx _ _ _ D.toCore
  let : InnerProductSpace Real Tx :=
    @InnerProductSpace.ofCore Real Tx _ _ _ D.toCore.toCore
  have ip (a b : Tx) : Inner.inner ℝ a b = G.inner x a b :=
    DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D a b
  have h₁ : A.IsSymmetric := fun u v => by rw [ip,ip,ha]
  have h₂ : B.IsSymmetric := fun u v => by rw [ip,ip,hb]
  let f := (G.inner x u).toLinearMap - (G.inner x v).toLinearMap
  have hh : ⊤ ≤ LinearMap.ker f := by
    rw [← LinearMap.IsSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute h₁ h₂ hab]
    refine iSup_le fun a => iSup_le fun b => ?_
    intro w hw
    exact sub_eq_zero.mpr (h a b w (Module.End.mem_eigenspace_iff.mp hw.1)
      (Module.End.mem_eigenspace_iff.mp hw.2))
  apply inner_ext_at G x
  intro w
  exact sub_eq_zero.mp (show f w = 0 from hh (Submodule.mem_top))

omit [T2Space M] in
theorem image_of_orthogonal (ha : Self G A) (v : Tx)
    (h : ∀ w : Tx, A w = 0 → G.inner x w v = 0) : ∃ z, A z = v := by
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := Iₙ) G x).metric
  let : InnerProductSpace.Core Real Tx := D.toCore
  let : NormedAddCommGroup Tx :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real Tx _ _ _ D.toCore
  let : InnerProductSpace Real Tx :=
    @InnerProductSpace.ofCore Real Tx _ _ _ D.toCore.toCore
  have ip (a b : Tx) : Inner.inner ℝ a b = G.inner x a b :=
    DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D a b
  have h₁ : A.IsSymmetric := fun u v => by rw [ip,ip,ha]
  change v ∈ LinearMap.range A
  rw [← h₁.adjoint_eq,← LinearMap.orthogonal_ker]
  intro w hw
  rw [ip]
  exact h w hw

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
