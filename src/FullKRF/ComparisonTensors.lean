import FullKRF.BallComparison
import FullKRF.WindowCharts

/-! # Comparing metric and complex tensors after restriction to the two open sets -/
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
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε r δ : ℝ}
    {J : TangentJ (𝓡 n) M} {L : TangentJ (𝓡 n) N}
    {A : SmoothRiemannianMetric (𝓡 n) M} {K : TangentJ (𝓡 n) M}
open TopologicalSpace DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace


namespace PointedComparison
variable (C : PointedComparison G x H y ε)
local notation "V" => EuclideanSpace ℝ (Fin n)

def Carries (K : TangentJ (𝓡 n) M) (L : TangentJ (𝓡 n) N) : Prop :=
  ∀ (z : C.U) (v : V), mfderiv (𝓡 n) (𝓡 n) C.φ z (K z.val v) =
    L (C.φ z).val (mfderiv (𝓡 n) (𝓡 n) C.φ z v)

theorem tensors (f : PartialDiffeomorph (𝓡 n) (𝓡 n) M N ∞)
    (hf : ∀ z : C.U, (C.φ z).val = f z.val) (hs : (C.U : Set M) ⊆ f.source)
    (hg : ∀ z ∈ C.U, ∀ v w, A.inner z v w =
      H.inner (f z) (mfderiv (𝓡 n) (𝓡 n) f z v) (mfderiv (𝓡 n) (𝓡 n) f z w))
    (hj : ∀ z ∈ C.U, ∀ v, mfderiv (𝓡 n) (𝓡 n) f z (K z v) =
      L (f z) (mfderiv (𝓡 n) (𝓡 n) f z v)) :
    C.pulled = A.restrictOpen C.U ∧ C.Carries K L := by
  have hd (z : C.U) (v : V) :
      (show V from mfderiv (𝓡 n) (𝓡 n) C.φ z v) = (show V from mfderiv (𝓡 n) (𝓡 n) f z.val v) := by
    rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp C.V]
    have he : (Subtype.val : C.V → N) ∘ C.φ = f ∘ (Subtype.val : C.U → M) := funext hf
    have h₁ : MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : C.U → M) z :=
      (contMDiff_subtype_val (I := 𝓡 n) (U := C.U) (n := ∞)).mdifferentiableAt (by decide)
    have h₂ := f.mdifferentiableAt (by decide) (hs z.property)
    have hc := mfderiv_comp_apply z h₂ h₁ v
    simp only [mfderiv_subtype_val_apply] at hc
    rw [he]
    exact hc
  constructor
  · apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [pulled,pullbackMetricCross_inner,SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    change H.inner (C.φ z).val (show V from mfderiv (𝓡 n) (𝓡 n) C.φ z v)
      (show V from mfderiv (𝓡 n) (𝓡 n) C.φ z w) = _
    rw [hd,hd,hf]
    exact (hg _ z.property v w).symm
  intro z v
  change (show V from mfderiv (𝓡 n) (𝓡 n) C.φ z (K z.val v)) =
    (show V from L (C.φ z).val (show V from mfderiv (𝓡 n) (𝓡 n) C.φ z v))
  rw [hd,hd,hf]
  exact hj _ z.property v

end PointedComparison
end Paper
end AncientKRF
end
