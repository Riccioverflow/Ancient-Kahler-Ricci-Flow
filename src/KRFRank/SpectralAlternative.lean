import KRFRank.SpectralUniform
import KRFRank.ParallelRepresentative

/-! # A parallel form is scalar or gives complementary projections of positive rank -/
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

theorem ParallelForm.Frame.scalar {D : ParallelForm g J} {x : M}
    {b : Fin Rk → TangentSpace I₁ x} {ρ : Fin Rk → ℝ}
    (hf : D.Frame x b ρ) {c : ℝ} (he : ∀ i, ρ i = c) :
    D.form x = c • metricTensor0S g x := by
  apply tensor0SSpace_ext 2 x
  intro z
  have hz : z = vec2 (I := I₁) (z 0) (z 1) := by funext i; fin_cases i <;> rfl
  rw [hz,Tensor0SSpace.smul_apply,smul_eq_mul,metricTensor0S_apply]
  suffices ∀ u v : TangentSpace I₁ x, formAt D.form x u v = c * g.inner x u v from this _ _
  intro u v
  rw [← hf.coordinates u]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,sum_apply,smul_apply,
    smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ * D.form x (vec2 (b i) v) = _
  rw [hf.eigen,he,mul_left_comm]

variable [NeZero n] [SigmaCompactSpace M] [ConnectedSpace M]

theorem parallel_alternative (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hs : ∀ x u v, B x (vec2 u v) = B x (vec2 v u))
    (hp : ∀ x, metricNabla0S g B x = 0) :
    (∃ c : ℝ, ∀ x, B x = c • metricTensor0S g x) ∨
    ∃ (D : TangentReflection g) (k l : ℕ),
      D.Parallel ∧ 0 < k ∧ 0 < l ∧ D.HasRank 1 k ∧ D.HasRank (-1) l := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let p := Classical.arbitrary M
  obtain ⟨b,ρ,ho,he⟩ := form_spectrum g (hs p)
  let D : ParallelForm g J := ⟨hk,B,hs,hp,ρ 0⟩
  have hf : D.Frame p b ρ := ⟨ho,he⟩
  by_cases ha : ∀ i, ρ i = ρ 0
  · left
    refine ⟨ρ 0,fun x => ?_⟩
    obtain ⟨f,h⟩ := D.frame_everywhere (ρ := ρ) (y := p) hc ⟨b,hf⟩ x
    exact h.scalar ha
  right
  obtain ⟨j,hj⟩ := not_forall.mp ha
  obtain ⟨k,l,hk',hl',h₁,h₂⟩ := D.complementary_ranks hc hf (i := 0) rfl hj
  exact ⟨D.reflection,k,l,D.reflection_parallel,hk',hl',h₁,h₂⟩

end TwoPlanes
end AncientKRF
end
