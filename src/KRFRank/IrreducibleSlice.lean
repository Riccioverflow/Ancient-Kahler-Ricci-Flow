import KRFRank.CompactSplit
import KRFRank.SpectralAlternative
import KRFRank.MeanPotential
import KRFRank.EinsteinScale

/-! # Parallel tensors and the Ricci class on an indecomposable compact slice -/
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
variable {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 2}

variable [NeZero n] [ConnectedSpace M] [CompactSpace M] [SimplyConnectedSpace M]

namespace NoCompactSplit

theorem scalar_form (hn : NoCompactSplit g) (hk : IsKahler g J)
    (hs : ∀ x u v, B x (vec2 u v) = B x (vec2 v u))
    (hp : ∀ x, metricNabla0S g B x = 0) :
    ∃ c : ℝ, ∀ x, B x = c • metricTensor0S g x := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  rcases parallel_alternative hk hc hs hp with h | ⟨D,k,l,hD,hk',hl',ha,hb⟩
  · exact h
  exact False.elim (D.splitting hD hk' hl' ha hb hn)

theorem zero_of_trace (hn : NoCompactSplit g) (hk : IsKahler g J)
    (hs : ∀ x u v, B x (vec2 u v) = B x (vec2 v u))
    (hp : ∀ x, metricNabla0S g B x = 0)
    (ht : ∀ x, metricTracePair0SAt g (B x) = 0) :
    ∀ x, B x = 0 := by
  obtain ⟨c,he⟩ := hn.scalar_form hk hs hp
  intro x
  have h := ht x
  rw [he,metricTracePair0SAt_smul,metricTracePair0SAt_metric,finrank_euclideanSpace_fin] at h
  have hc := (mul_eq_zero.mp h).resolve_right (by exact_mod_cast NeZero.ne n)
  rw [he,hc,zero_smul]

theorem mean_potential (hn : NoCompactSplit g) (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) :
    MeanPotential g J := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨f,hf,hp⟩ := parallel_representative hk hb
  have hz := hn.zero_of_trace hk (primitive_symm hk f _) hp
    (fun x => primitive_trace_general hk f x (hf x))
  rw [finrank_euclideanSpace_fin] at hz
  exact ⟨f,hf,(primitive_zero_iff hk f _).mp hz⟩

theorem einstein (hn : NoCompactSplit g) (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (hr : ∀ x y, metricScalarAt g x = metricScalarAt g y) :
    ∃ c : ℝ, Einstein g c := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hp := parallel_ricci_of_constant_scalar hk hb (fun x => hr x (Classical.arbitrary M))
  have hs (x : M) (u v : TangentSpace I₁ x) :
      metricRicci g x (vec2 u v) = metricRicci g x (vec2 v u) := by
    simp only [metricRicci_apply,metricRicciAt_apply_eq_ricciTensor,ricciTensor_symm g x u v]
  obtain ⟨c,he⟩ := hn.scalar_form hk hs hp
  refine ⟨c,fun x u v => ?_⟩
  rw [← metricRicciAt_apply_eq_ricciTensor,← metricRicci_apply,he,Tensor0SSpace.smul_apply,
    smul_eq_mul,metricTensor0S_apply]
  rfl

end NoCompactSplit
end AncientKRF
end
