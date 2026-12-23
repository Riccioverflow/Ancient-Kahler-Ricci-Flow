import FullKRF.CrossTransfer
import FullKRF.CrossReach
import FullKRF.SmallerNormal
import KRFRank.CartanGlobal

/-! # Prescribing a global local isometry between two compact manifolds of parallel curvature -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]


namespace Paper.Cross
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] {k : SmoothRiemannianMetric (𝓡 n) N}
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}

open Filter TopologicalSpace
open scoped Topology

variable {U : Set M} {a b : M → N}



open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

theorem develop [NeZero n] [CompactSpace M] [CompactSpace N] [SimplyConnectedSpace M]
    [ConnectedSpace N] (h : Symmetry.ParallelRadial g) (h' : Symmetry.ParallelRadial k)
    {q : N} (L : En ≃L[ℝ] En)
    (hi : ∀ v w : En, k.inner q (L v) (L w) = g.inner p v w)
    (hr : ∀ v w u : En, Symmetry.radial k q (L v) (L w) (L u) = Symmetry.radial g p v w u) :
    ∃ a : M → N, a p = q ∧ (mfderiv I I a p : En →L[ℝ] En) = L.toContinuousLinearMap ∧
      ∀ x, IsoAt g k x a := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold I₁ 1 M := IsManifold.of_le («I» := I₁) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₁ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle I₁ M) := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle En (fun x : M => TangentSpace I₁ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₁ M
  let m : MetricSpace M := HopfRinow.riemMetricSpace («I» := I₁) (M := M)
  let : MetricSpace M := m
  let : PseudoMetricSpace M := m.toPseudoMetricSpace
  let : PseudoEMetricSpace M := m.toPseudoEMetricSpace
  let : UniformSpace M := m.toUniformSpace
  let : IsRiemannianManifold I₁ M := ⟨fun _ _ => rfl⟩
  let : @CompleteSpace M m.toUniformSpace := (RiemannianMetricComplete.of_compact g).complete
  have hE : IsMetricNorm («I» := I₁) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  let : IsManifold I₁ 1 N := IsManifold.of_le («I» := I₁) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace I₁ N
  let : T3Space N := inferInstance
  let : T2Space (TangentBundle I₁ N) := inferInstance
  let : RiemannianBundle (fun x : N => TangentSpace I₁ x) := ⟨k.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle En (fun x : N => TangentSpace I₁ x) :=
    ⟨⟨k.inner,k.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric I₁ N
  let m' : MetricSpace N := HopfRinow.riemMetricSpace («I» := I₁) (M := N)
  let : MetricSpace N := m'
  let : PseudoMetricSpace N := m'.toPseudoMetricSpace
  let : PseudoEMetricSpace N := m'.toPseudoEMetricSpace
  let : UniformSpace N := m'.toUniformSpace
  let : IsRiemannianManifold I₁ N := ⟨fun _ _ => rfl⟩
  let : @CompleteSpace N m'.toUniformSpace := (RiemannianMetricComplete.of_compact k).complete
  have hF : IsMetricNorm («I» := I₁) k := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm k x w
  have h₀ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,h₁,h₂⟩ := (h₀.and
    (((smaller hE).and (smaller hF)).filter_mono nhdsWithin_le_nhds)).exists
  have hpos : 0 < ρ := hρ
  refine reach hpos ?_ (show Matches g k p q L from ⟨hi,hr⟩)
  intro x y D hm
  obtain ⟨e,he⟩ := h₁ hpos x
  obtain ⟨f,hf⟩ := h₂ hpos y
  obtain ⟨hz,hd⟩ := move_center he hf hm
  refine ⟨transfer e f D,hz,hd,fun z hx => ?_⟩
  rw [← he.target] at hx
  exact ⟨local_move he hf hm hx,move_inner he hf h h' hm hx⟩

end Paper.Cross
end AncientKRF
end
