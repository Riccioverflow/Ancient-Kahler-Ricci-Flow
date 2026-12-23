import FullKRF.Paper11
import FullKRF.RealFlowCover
import FullKRF.ModelIsometry
import FullKRF.PointFactor
import KRFRank.AffineMetric

/-! # The Kähler branch of the real classification in all dimensions -/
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
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 110000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open Product Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem symmetry_of_hermitian (hs : CompactHermitianSymmetric F J) (ht : t ≤ 0) :
    GlobalSymmetry (F.S.metric t) := by
  intro x
  obtain ⟨s,hx,hi,hd,_,he⟩ := hs.2.2.2 x
  exact ⟨s,hx,hi,hd,he t ht⟩

theorem RealFlowCover.of_hermitian_model {d l : ℕ} {B : RicciFactor.{u} d κ}
    (hs : CompactHermitianSymmetric B.flow B.complex) (hm : Product.Models B l F J)
    (hd : d + 2*l = n) :
    ∃ P : RealFlowCover F, P.k = d ∧ P.m = 2*l ∧ Subsingleton (coveringDeckGroup P.projection) := by
  let : T2Space (EuclideanSpace ℝ (Fin (2*l))) := inferInstance
  let : CompactSpace B.N := hs.1
  let N : SymmetricFactor.{u} d :=
    { X := B.N, g := B.flow.S.metric 0, symm := symmetry_of_hermitian hs le_rfl }
  obtain ⟨e,_,he⟩ := hm
  have hdim : Module.finrank ℝ (CSpace l) = 2*l := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (CSpace l),Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  let L : EuclideanSpace ℝ (Fin (2*l)) ≃ₗᵢ[ℝ] CSpace l :=
    ((stdOrthonormalBasis ℝ (CSpace l)).reindex (finCongr hdim)).repr.symm
  let a := (Diffeomorph.refl (𝓡 d) B.N ∞).prodCongrCross L.toContinuousLinearEquiv.toDiffeomorph
  let q := a.trans e
  have hc : IsCoveringMap q := (identity_cover M).comp_homeomorph q.toHomeomorph
  have hf : Subsingleton (coveringDeckGroup q) := by
    constructor
    intro b c
    apply Subtype.ext
    apply Equiv.ext
    intro z
    exact q.injective ((coveringDeckGroup_map b z).trans (coveringDeckGroup_map c z).symm)
  have hp (t : ℝ) (ht : t ≤ 0) :
      localPullMetric (F.S.metric t) q q.isLocalDiffeomorph =
        (B.flow.S.metric t).prod (euclideanMetric (E := EuclideanSpace ℝ (Fin (2*l)))) := by
    have ha : pullbackMetricCross (F.S.metric t) q =
        (B.flow.S.metric t).prod (euclideanMetric (E := EuclideanSpace ℝ (Fin (2*l)))) := by
      unfold q a
      rw [← pullbackMetricCross_trans,he _ ht,pullbackMetricCross_prodCongrCross,
        linear_pull_euclidean,pullbackMetricCross_refl]
    rw [← ha]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    rfl
  have hsc (t : ℝ) (ht : t < 0) (x y : B.N) : B.flow.S.scalar t x = B.flow.S.scalar t y :=
    (symmetry_of_hermitian hs ht.le).scalar x y
  have hev (t : ℝ) (ht : t ≤ 0) (x : B.N × EuclideanSpace ℝ (Fin (2*l)))
      (v w : TangentSpace ((𝓡 d).prod (𝓡 (2*l))) x) :
      (localPullMetric (F.S.metric t) q q.isLocalDiffeomorph).inner x v w =
        (B.flow.S.metric 0).inner x.1 v.1 w.1 -
        2*t * ricciTensor (B.flow.S.metric 0) x.1 v.1 w.1 +
          (euclideanMetric (E := EuclideanSpace ℝ (Fin (2*l)))).inner x.2 v.2 w.2 := by
    rw [hp t ht,SmoothRiemannianMetric.prod_inner,
      (TwoPlanes.affine_metric_of_scalar B.solution.kahler B.solution.bk hsc ht x.1 v.1 w.1).2]
  exact ⟨⟨⟨d,2*l,hd,N,q,q.isLocalDiffeomorph,q.surjective,hc,hp 0 le_rfl⟩,
    inferInstanceAs (Finite (coveringDeckGroup q)),hev⟩,rfl,rfl,hf⟩

/-- Theorem 1.2 for a fixed Kähler structure, with the deck group in fact trivial. -/
theorem theorem_1_2_kahler [ConnectedSpace M] (h : RealKappa F κ) (hj : F.Kahler J) :
    ∃ P : RealFlowCover F, Subsingleton (coveringDeckGroup P.projection) := by
  have hk : F.KappaSolution J κ := ⟨hj,h.pic.bk J,h.bounded,h.nc⟩
  obtain ⟨m,k,hn,hle,B,hs,hm⟩ := hk.theorem_3_3_product.2
  obtain ⟨P,_,_,hf⟩ := RealFlowCover.of_hermitian_model hs hm (by omega)
  exact ⟨P,hf⟩

end Paper
end AncientKRF
end
