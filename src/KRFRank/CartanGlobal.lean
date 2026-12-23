import KRFRank.LocalReflection
import KRFRank.NormalMap
import KRFRank.Matches
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Cartan extension and the all-time criterion for compact κ-solutions -/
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
open Filter
open scoped Topology
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


namespace Symmetry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable [NeZero n] [CompactSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}


theorem ParallelRadial.local_reflections (h : ParallelRadial g)
    (hc : RiemannianMetricComplete g) :
    ExtendsLocally g ∧ ∀ p, LocalReflection g p := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace En M
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₁ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle I₁ M) := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle En (fun x : M => TangentSpace I₁ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₁ M
  let m : MetricSpace M := HopfRinow.riemMetricSpace (I := I₁) (M := M)
  let : MetricSpace M := m
  let : PseudoMetricSpace M := m.toPseudoMetricSpace
  let : PseudoEMetricSpace M := m.toPseudoEMetricSpace
  let : UniformSpace M := m.toUniformSpace
  let : IsRiemannianManifold I₁ M := ⟨fun _ _ => rfl⟩
  let : @CompleteSpace M m.toUniformSpace := hc.complete
  have hE : IsMetricNorm (I := I₁) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  obtain ⟨ρ,hr,hρ⟩ := normals hE
  have make (p q : M) (L : En ≃L[ℝ] En) (hm : Matches g p q L) :
      ∃ a : M → M, a p = q ∧ (mfderiv I₁ I₁ a p : En →L[ℝ] En) = L.toContinuousLinearMap ∧
        ∀ x ∈ Metric.ball p ρ, IsoAt g x a := by
    obtain ⟨e,he⟩ := hρ p
    obtain ⟨f,hf⟩ := hρ q
    obtain ⟨hz,hd⟩ := he.move_center hf hm
    refine ⟨move e f L,hz,hd,fun x hx => ?_⟩
    rw [← he.target] at hx
    exact ⟨he.local_move hf hm hx,he.move_inner hf h hm hx⟩
  constructor
  · intro x
    obtain ⟨U,⟨ho,hx,hU⟩,hu⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
      (Metric.ball_mem_nhds x (half_pos hr))
    refine ⟨U,hx,ho,hU.isConnected.isPreconnected,fun y hy a ha => ?_⟩
    obtain ⟨L,hl,hd⟩ := iso_matches ha
    obtain ⟨b,hb,hb',hi⟩ := make y (a y) L hl
    refine ⟨b,fun z hz => hi z ?_,Prod.ext hb (hb'.trans hd)⟩
    have h₁ := Metric.mem_ball.mp (hu hy)
    have h₂ := Metric.mem_ball.mp (hu hz)
    rw [Metric.mem_ball]
    linarith only [dist_triangle_right z y x,h₁,h₂]
  · intro p
    obtain ⟨a,hp,hd,ha⟩ := make p p _ (neg_matches g p)
    exact ⟨a,eventually_of_mem (Metric.ball_mem_nhds p hr) ha,hp,
      fun z => DFunLike.congr_fun hd z⟩

theorem compact_of_parallel_past (h : F.KappaSolution J κ)
    (hp : ∀ t ≤ 0, ∃ a ≤ t, ParallelRadial (F.S.metric a)) :
    CompactHermitianSymmetric F J := by
  apply compact_of_local h
  intro p t ht
  obtain ⟨a,ha,hg⟩ := hp t ht
  obtain ⟨he,hr⟩ := hg.local_reflections (F.complete a (ha.trans ht))
  exact ⟨a,ha,he,hr p⟩

end Symmetry
end AncientKRF
end
