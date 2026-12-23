import FullKRF.ContractibleFlat
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpaceProper
import DifferentialGeometry.Geometry.Comparison.Soul.PositiveEuclidean

/-! # A noncompact nonflat Type-I solution has a plane of zero curvature at each time -/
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

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem WeakPIC2.standard (h : WeakPIC2 F) (ht : t ≤ 0) (x : M)
    (v w : TangentSpace (𝓡 n) x) :
    0 ≤ metricRm04StandardAt (F.S.metric t) x v w w v := by
  have alg := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (F.S.metric t) x)
  have he : metricRm04StandardAt (F.S.metric t) x v w w v =
      -metricRm04StandardAt (F.S.metric t) x v w v w :=
    (alg.pair_swap _ _ _ _).trans (alg.anti_first _ _ _ _)
  rw [he]
  exact h.sectional ht x v w

variable [ConnectedSpace M] [NoncompactSpace M]

theorem RealKappa.not_positive (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (ht : t ≤ 0) : ¬ HasPositiveSectionalCurvature (F.S.metric t) := by
  intro hsec
  have hd := hn.two_le
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  let : MetricSpace M := inducedMetricSpace (F.S.metric t)
  let : ProperSpace M := inducedMetricSpace_properSpace_of_riemannianMetricComplete (F.complete t ht)
  let g := F.S.metric t
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  obtain ⟨_,e,_⟩ := Comparison.Soul.exists_diffeomorph_euclidean_of_positiveSectionalCurvature
    g (isMetricNorm_of_riemannianBundle g) hsec (show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n by rw [finrank_euclideanSpace_fin])
  let : ContractibleSpace M := e.toHomeomorph.contractibleSpace_iff.mpr inferInstance
  exact flat_of_contractible h hi hn

theorem RealKappa.null_plane (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (ht : t ≤ 0) : ∃ (x : M) (v w : TangentSpace (𝓡 n) x),
      0 < (F.S.metric t).inner x v v * (F.S.metric t).inner x w w -
        ((F.S.metric t).inner x v w) ^ 2 ∧
      F.S.rm04 t x (vec4 (I := 𝓡 n) v w w v) = 0 := by
  have hneg := h.not_positive hi hn ht
  change ¬ ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x, LinearIndependent ℝ ![v,w] →
    0 < metricRm04StandardAt (F.S.metric t) x v w w v at hneg
  push Not at hneg
  obtain ⟨x,v,w,hvw,hle⟩ := hneg
  refine ⟨x,v,w,gram_determinant_pos (F.S.metric t) x v w hvw,?_⟩
  simpa only [SolutionFamily.rm04,metricRm04_apply,metricRm04StandardAt,tensor04StandardAt] using
    (le_antisymm hle (h.pic.standard ht x v w))

end Paper
end AncientKRF
end
