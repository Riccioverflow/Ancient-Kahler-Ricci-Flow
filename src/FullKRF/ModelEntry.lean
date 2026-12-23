import FullKRF.KahlerModels
import KRFFactor.Bishop

/-! # Normalized noncompact Kähler κ-solutions give models and noncollapse passes to the compact factor -/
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

open Factor Product Whole
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

variable {k m : ℕ}

theorem KahlerPresentation.noncollapsed (P : KahlerPresentation F J m) (hn : F.Noncollapsed κ) :
    P.A.flow.Noncollapsed (κ / unitVol (2*(m-P.k))) := by
  have hd : Module.finrank ℝ (CSpace (m-P.k)) = 2*(m-P.k) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (CSpace (m-P.k)),Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  have hl := P.lt
  let : NeZero (Module.finrank ℝ (CSpace (m-P.k))) := ⟨by omega⟩
  intro t ht
  have h := (hn t ht).cross P.e
  rw [P.metric t ht] at h
  rw [← hd]
  apply noncollapsed_of_flat_right _ _ euclideanMetric_complete _ _ h
  · intro x v
    rw [euclideanMetric_ricciTensor,zero_mul]
  · exact euclideanMetric_scalarCurvature

theorem InKahlerModels.noncompact (h : InKahlerModels G J m κ) : NoncompactSpace M := by
  obtain ⟨_,F,_,_,_,⟨P⟩⟩ := h
  exact P.noncompact

theorem InKahlerModels.kahler (h : InKahlerModels G J m κ) : IsKahler G J := by
  obtain ⟨_,F,rfl,hJ,_,_⟩ := h
  exact hJ 0 le_rfl

theorem InKahlerModels.nonflat (h : InKahlerModels G J m κ) (x : M) :
    metricRm04At G x ≠ 0 := by
  intro hz
  exact one_ne_zero ((h.1 x).symm.trans (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ hz))

theorem KahlerData.presentation [ConnectedSpace M] [NoncompactSpace M]
    (h : KahlerData F J κ) (hd : n = 2*m) : Nonempty (KahlerPresentation F J m) := by
  obtain ⟨r,k,hn,hk,B,hs,e,hJ,he⟩ := h.solution.theorem_3_3_product.2
  obtain rfl : r = m := by omega
  have hl : k < r := by
    by_contra! hkr
    let : CompactSpace B.N := hs.1
    let : Subsingleton (CSpace (r-k)) := by rw [Nat.sub_eq_zero_of_le hkr]; infer_instance
    let : CompactSpace (CSpace (r-k)) := ⟨Set.Subsingleton.isCompact
      (fun _ _ _ _ => Subsingleton.elim _ _)⟩
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)) e.toHomeomorph.compactSpace
  have hsc (t : ℝ) (ht : t < 0) (x y : B.N) : B.flow.S.scalar t x = B.flow.S.scalar t y :=
    (symmetry_of_hermitian hs ht.le).scalar x y
  let A : HermitianFactor.{u} k :=
    { X := B.N, flow := B.flow, complex := B.complex, symmetric := hs
      canonical := fun _ ht x v w =>
        (TwoPlanes.affine_metric_of_scalar B.solution.kahler B.solution.bk hsc ht x v w).2 }
  exact ⟨⟨hn,k,hl,A,e,hJ,he⟩⟩

theorem KahlerData.model_of_normalized [ConnectedSpace M] [NoncompactSpace M]
    (h : KahlerData F J κ) (hd : n = 2*m) {p : M} (hp : F.S.scalar 0 p = 1) :
    InKahlerModels (F.S.metric 0) J m κ := by
  obtain ⟨P⟩ := h.presentation hd
  exact ⟨fun x => (P.scalar_constant le_rfl x p).trans hp,F,rfl,h.kahler,h.nc,⟨P⟩⟩

end Paper
end AncientKRF
end
