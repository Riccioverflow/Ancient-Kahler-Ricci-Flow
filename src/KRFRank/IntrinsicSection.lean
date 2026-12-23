import KRFRank.RicciPlane
import KRFRank.OperatorRank
import KRFRank.ScalarRank

/-! # Intrinsic zero curvature tests for classification, with a possible flat factor -/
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

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


open TwoPlanes Backward

open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

omit [ConnectedSpace M] in
theorem Product.Models.positive_section {d k : ℕ} {B : RicciFactor.{u} d κ}
    (h : Product.Models B k F J) {t : ℝ} (ht : t ≤ 0)
    (hp : ∀ x : B.N, ∀ y z : TangentSpace (𝓡 d) x,
      (B.flow.S.metric t).inner x y y = 1 → (B.flow.S.metric t).inner x z z = 1 →
      (B.flow.S.metric t).inner x y z = 0 → 0 < paperRm (B.flow.S.metric t) x y z y z)
    {p : M} {u v : TangentSpace (𝓡 n) p} (hr : RicciPlane (F.S.metric t) p u v) :
    0 < paperRm (F.S.metric t) p u v u v := by
  obtain ⟨e,_,he⟩ := h
  obtain ⟨x,rfl⟩ := e.surjective p
  let D : (EuclideanSpace ℝ (Fin d) × CSpace k) ≃ₗ[ℝ] TangentSpace (𝓡 n) (e x) :=
    (e.mfderivToContinuousLinearEquiv (by decide) x).toLinearEquiv
  let A : TangentSpace (𝓡 n) (e x) → TangentSpace (𝓡 d) x.1 := fun v => (D.symm v).1
  have hval (u v y z : TangentSpace (𝓡 n) (e x)) :
      metricRm04StandardAt (F.S.metric t) (e x) u v y z =
        metricRm04StandardAt (B.flow.S.metric t) x.1 (A u) (A v) (A y) (A z) := by
    have H := metricRm04Standard_pullbackCross (F.S.metric t) e x
      (D.symm u) (D.symm v) (D.symm y) (D.symm z)
    change _ = metricRm04StandardAt (F.S.metric t) (e x) (D (D.symm u)) (D (D.symm v))
      (D (D.symm y)) (D (D.symm z)) at H
    simp only [D.apply_symm_apply,he _ ht] at H
    rw [← H,metricRm04StandardAt_apply,metricRm04At_productMetric_apply,
      euclideanMetric_metricRm04At_eq_zero,zero_apply,add_zero,
      metricRm04StandardAt_apply]
    apply congrArg
    funext i
    fin_cases i <;> rfl
  have hric (a b : TangentSpace (𝓡 n) (e x)) :
      ricciTensor (F.S.metric t) (e x) a b =
        ricciTensor (B.flow.S.metric t) x.1 (A a) (A b) := by
    have r := ricciTensor_cross (F.S.metric t) e x (D.symm a) (D.symm b)
    rw [he t ht,ricciTensor_productMetric,euclideanMetric_ricciTensor,add_zero] at r
    change _ = ricciTensor (F.S.metric t) (e x) (D (D.symm a)) (D (D.symm b)) at r
    rw [D.apply_symm_apply,D.apply_symm_apply] at r
    exact r.symm
  have hA : RicciPlane (B.flow.S.metric t) x.1 (A u) (A v) := by
    change RicciPlane (F.S.metric t) (e x) u v at hr
    unfold RicciPlane at hr
    rw [hric,hric,hric] at hr
    exact hr
  change 0 < -metricRm04StandardAt (F.S.metric t) (e x) u v u v
  rw [hval]
  exact hA.section (B.solution.kahler _ ht) (hp _)

theorem AncientFlow.KappaSolution.positive_section_of_failure
    (h : F.KappaSolution J κ) {s : ℝ} (hs : s ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric s) p < 6) (hn : ¬ Classification F J)
    {t : ℝ} (ht : t < 0) {x : M} {u v : TangentSpace (𝓡 n) x}
    (ha : RicciPlane (F.S.metric t) x u v) :
    0 < paperRm (F.S.metric t) x u v u v := by
  obtain ⟨d,_,_,_,_,⟨i,hi⟩,hd,_,he,_⟩ := h.classification_or_factor.resolve_left hn
  have h₁ := he s hs p
  obtain ⟨_,_,B,_,_,hm,_,hp⟩ := (h.rank_four_positive hs
    (show ricciRank (F.S.metric s) p = 4 by omega)).resolve_left hn
  exact hm.positive_section ht.le (hp t ht) ha

theorem AncientFlow.KappaSolution.theorem_3_3_of_null_section_rank_lt_six
    (h : F.KappaSolution J κ) {s : ℝ} (hs : s ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric s) p < 6) {t : ℝ} (ht : t < 0)
    {x : M} {u v : TangentSpace (𝓡 n) x}
    (ha : RicciPlane (F.S.metric t) x u v) (hz : paperRm (F.S.metric t) x u v u v ≤ 0) :
    Classification F J := by
  by_contra hn
  exact (h.positive_section_of_failure hs hr hn ht ha).not_ge hz

theorem AncientFlow.KappaSolution.theorem_3_3_of_null_bisec_rank_lt_six
    (h : F.KappaSolution J κ) {s : ℝ} (hs : s ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric s) p < 6) {t : ℝ} (ht : t < 0)
    {x : M} {u v : TangentSpace (𝓡 n) x}
    (hu : 0 < ricciTensor (F.S.metric t) x u u)
    (hv : 0 < ricciTensor (F.S.metric t) x v v)
    (hz : bisec (paperRm (F.S.metric t) x) (J x) u v ≤ 0) : Classification F J := by
  have hk := h.kahler t ht.le
  rw [(hk.identities x).b_sectional] at hz
  rcases ricci_plane_or_rotate hk (h.bk t ht.le x) hu hv with h₁|h₂
  · apply h.theorem_3_3_of_null_section_rank_lt_six hs hr ht h₁
    linarith only [hz,h.sectional_of_rank_lt_six hs hr ht.le x u (J x v)]
  apply h.theorem_3_3_of_null_section_rank_lt_six hs hr ht h₂
  linarith only [hz,h.sectional_of_rank_lt_six hs hr ht.le x u v]

end AncientKRF
end
