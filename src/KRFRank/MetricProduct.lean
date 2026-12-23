import KRFRank.GlobalProduct
import KRFRank.ProductSlice
import KRFRank.CartanGlobal

/-! # Two complementary smooth retractions on an original compact slice -/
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
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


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


namespace TwoPlanes.TangentReflection

def CoordinateProjection (P : En →L[ℝ] En) (m : M → M → M) (p : M) : Prop :=
  ∃ e : PartialDiffeomorph I₁ I₁ En M ∞, 0 ∈ e.source ∧ e 0 = p ∧
    mfderiv I₁ I₁ e 0 = ContinuousLinearMap.id ℝ En ∧
    ∀ᶠ v in 𝓝 (0:En), m (e v) p = e (P v)

structure MetricProduct (D : TangentReflection g) (c : ℝ) (m : M → M → M) : Prop where
  law : RectangleLaw m
  iso : Rigid (g.prod g) (Rectangles.exchange m)
  first : ∀ p, CoordinateProjection (D.project c p) m p
  second : ∀ p, CoordinateProjection (D.project (-c) p) (Function.swap m) p

omit [SigmaCompactSpace M] [ConnectedSpace M] in
theorem MetricProduct.swap {D : TangentReflection g} {c : ℝ} {m : M → M → M}
    (h : D.MetricProduct c m) : D.MetricProduct (-c) (Function.swap m) := by
  refine ⟨⟨h.law.diag,fun x y z w => h.law.rect w z y x⟩,
    (Rigid.swap g).comp h.iso,h.second,?_⟩
  rw [neg_neg]
  exact h.first

end TwoPlanes.TangentReflection

theorem TwoPlanes.TangentReflection.metric_product [NeZero n] [CompactSpace M]
    [SimplyConnectedSpace M] (D : TangentReflection g)
    (h : D.Parallel) (hc : RiemannianMetricComplete g) :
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
  obtain ⟨μ,hμ⟩ := D.global_product h hE (show (1:ℝ)*1=1 by norm_num)
  exact ⟨μ,hμ.law,hμ.iso,hμ.first,hμ.second⟩

theorem TwoPlanes.ProductSlice.metric_product [NeZero n] [CompactSpace M] [SimplyConnectedSpace M]
    (h : ProductSlice g J) (hc : RiemannianMetricComplete g) :
    ∃ (D : PlaneOrder g J) (m : M → M → M), D.reflection.MetricProduct 1 m := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace En M
  obtain ⟨D⟩ := h.ordering
  exact ⟨D,D.reflection.metric_product (D.reflection_parallel h) hc⟩

theorem AncientFlow.KappaSolution.metric_product_four [CompactSpace M] (h : F.KappaSolution J κ)
    (hd : n = 4) {b : ℝ} (hb : b < 0) {p : M}
    (hp : ∃ e, ProductAt (F.S.metric b) J p e) {t : ℝ} (ht : t ≤ b) :
    ∃ (D : PlaneOrder (F.S.metric t) J) (m : M → M → M), D.reflection.MetricProduct 1 m := by
  let : NeZero n := ⟨by omega⟩
  let : SimplyConnectedSpace M := h.simply_of_compact
  exact (h.product_slice_four hd hb hp ht).metric_product (F.complete _ (ht.trans hb.le))

end AncientKRF
end
