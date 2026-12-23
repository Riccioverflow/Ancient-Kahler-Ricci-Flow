import KRFRank.MaximumSpan
import KRFRank.ProjectionParallel
import KRFRank.ParallelScalar
import KRFRank.Compact
import KRFRank.ParallelCriterion

/-! # Rigidity of an indecomposable compact positive Einstein slice -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
namespace AncientKRF
open EntropyRigidity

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


variable [NeZero n] [ConnectedSpace M] [CompactSpace M] [SimplyConnectedSpace M]


theorem NoCompactSplit.maximal_span (hn : NoCompactSplit g) {c : ℝ}
    (h : MaxFamily g J c) (x : M) : maxSpan g J c x = ⊤ := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : T2Space (TangentBundle I₁ M) := inferInstance
  obtain ⟨d,hd⟩ := hn.scalar_form h.kahler (B := h.projectionForm)
    (fun y u v => maxProjection_symm u v) h.projection_parallel
  refine h.span_of_scalar (d := d) fun a b => ?_
  rw [← h.projection_value,hd,Tensor0SSpace.smul_apply,smul_eq_mul,metricTensor0S_apply]
  rfl

variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {κ : ℝ}

theorem NoCompactSplit.parallel_einstein {t l : ℝ} (ht : t ≤ 0)
    (hn : NoCompactSplit (F.S.metric t)) (h : F.KappaSolution J κ)
    (he : Einstein (F.S.metric t) l) : Symmetry.ParallelCurvature (F.S.metric t) := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hl := he.positive (h.compact_ricci_positive t ht)
  obtain ⟨c,hc⟩ := he.max_family ht hl h.kahler h.bk
  exact fun x => hc.parallel_of_span (hn.maximal_span hc x)

theorem NoCompactSplit.parallel_scalar {t : ℝ} (ht : t ≤ 0)
    (hn : NoCompactSplit (F.S.metric t)) (h : F.KappaSolution J κ)
    (hr : ∀ x y, F.S.scalar t x = F.S.scalar t y) :
    Symmetry.ParallelCurvature (F.S.metric t) := by
  obtain ⟨_,he⟩ := hn.einstein (h.kahler t ht) (h.bk t ht) hr
  exact hn.parallel_einstein ht h he

end AncientKRF
end
