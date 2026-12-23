import KRFRank.OrthogonalEigen
import KRFRank.SpectralAlternative

/-! # A single point of positive orthogonal bisectional curvature suffices for the scalar criterion -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
namespace AncientKRF

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]
  {J : TangentJ (𝓡 n) M}

open TwoPlanes
open Filter
open scoped Topology

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}


namespace TwoPlanes
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open TensorNabla TensorNabla.Regularity
local notation "Rk" => Module.finrank ℝ En
local notation "Fn" => C^∞⟮I₁,M;ℝ⟯
variable {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 2}

variable [NeZero n] [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M]

variable {p : M}
theorem OrthogonalPositiveAt.scalar_form (h : OrthogonalPositiveAt g J p) (hk : IsKahler g J)
    (hs : ∀ x u v, B x (vec2 u v) = B x (vec2 v u))
    (hj : ∀ u v, B p (vec2 (J p u) (J p v)) = B p (vec2 u v))
    (hp : ∀ x, metricNabla0S g B x = 0) :
    ∃ c : ℝ, ∀ x, B x = c • metricTensor0S g x := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨b,ρ,ho,he⟩ := form_spectrum g (hs p)
  let D : ParallelForm g J := ⟨hk,B,hs,hp,ρ 0⟩
  have hf : D.Frame p b ρ := ⟨ho,he⟩
  have ha (i) : ρ i = ρ 0 := h.eigen_equal hk (hs p) hj hp
    (by simp [ho]) (by simp [ho]) (he i) (he 0)
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  refine ⟨ρ 0,fun x => ?_⟩
  obtain ⟨f,hf'⟩ := D.frame_everywhere (ρ := ρ) (y := p) hc ⟨b,hf⟩ x
  exact hf'.scalar ha

theorem OrthogonalPositiveAt.einstein (h : OrthogonalPositiveAt g J p) (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (hr : ∀ x y, metricScalarAt g x = metricScalarAt g y) :
    ∃ c : ℝ, Einstein g c := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hp := parallel_ricci_of_constant_scalar hk hb (fun x => hr x (Classical.arbitrary M))
  have hs (x : M) (u v : TangentSpace I₁ x) :
      metricRicci g x (vec2 u v) = metricRicci g x (vec2 v u) := by
    simp only [metricRicci_apply,metricRicciAt_apply_eq_ricciTensor,ricciTensor_symm g x u v]
  have hj (u v : TangentSpace I₁ p) :
      metricRicci g p (vec2 (J p u) (J p v)) = metricRicci g p (vec2 u v) := by
    simp only [metricRicci_apply,metricRicciAt_apply_eq_ricciTensor,hk.ricci_J]
  obtain ⟨c,he⟩ := h.scalar_form hk hs hj hp
  refine ⟨c,fun x u v => ?_⟩
  rw [← metricRicciAt_apply_eq_ricciTensor,← metricRicci_apply,he,Tensor0SSpace.smul_apply,
    smul_eq_mul,metricTensor0S_apply]
  rfl

end TwoPlanes
end AncientKRF
end
