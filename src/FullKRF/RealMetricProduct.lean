import FullKRF.RealUniformBalls
import FullKRF.RealRicci
import FullKRF.RicNonneg
import KRFRank.GlobalOfMix
import KRFRank.UniformMix
import KRFRank.MetricProduct

/-! # Global metric product associated to a parallel reflection on any weak PIC2 κ-solution slice -/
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
open Product Whole Paper
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {κ : ℝ}


open TwoPlanes Rectangles
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}


theorem TwoPlanes.TangentReflection.complete_ricci_product [NeZero n]
    [SimplyConnectedSpace M] (D : TangentReflection g)
    (h : D.Parallel) (hc : RiemannianMetricComplete g)
    (hb : ∀ x, RealPropagation.RicNonneg g x) (hn : SliceNoncollapsed g κ)
    {K : ℝ} (hK : 0 < K) (hB : ∀ x, rmNorm g x ≤ K) :
    ∃ m : M → M → M, D.MetricProduct 1 m := by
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
  obtain ⟨ρ,hρ,ha⟩ := Radius.uniform_of_ricci hE hb hn hK hB
  obtain ⟨μ,hμ⟩ := D.global_of_mix h hE (show (1:ℝ)*1=1 by norm_num)
    ⟨ρ,hρ,fun x => mix_of_framed hρ (ha x).some⟩
  exact ⟨μ,hμ.law,hμ.iso,hμ.first,hμ.second⟩

theorem Paper.RealKappa.metric_product_of_parallel [NeZero n] [SimplyConnectedSpace M]
    (h : Paper.RealKappa F κ) {t : ℝ} (ht : t ≤ 0) {D : TangentReflection (F.S.metric t)}
    (hd : D.Parallel) : ∃ m : M → M → M, D.MetricProduct 1 m := by
  obtain ⟨K,hK,hB⟩ := h.bounded
  exact D.complete_ricci_product hd (F.complete _ ht) (fun x => (h.pic _ ht x).ricci x)
    (h.nc _ ht) (show 0 < K + 1 by linarith) (fun x => (hB _ ht x).trans (le_add_of_nonneg_right zero_le_one))

end AncientKRF
end
