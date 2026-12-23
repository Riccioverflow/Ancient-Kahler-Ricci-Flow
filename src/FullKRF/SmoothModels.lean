import FullKRF.Paper26
import FullKRF.RealMatching
import FullKRF.ModelDimension
import FullKRF.DistanceSmooth
import FullKRF.DistanceSpeed
import FullKRF.RealChartScale

/-! # Smooth isometries for the real model space and its compact factors -/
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

universe v

/-- In the finite list the representative is related to the original
metric by a smooth diffeomorphism with exact metric pullback. -/
theorem lemma_2_6_smooth (n : ℕ) (κ : ℝ) :
    ∃ s : Finset (RealModel.{u} n κ),
      ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        [IsManifold (𝓡 n) ∞ X] [T2Space X] [SigmaCompactSpace X]
        {g : SmoothRiemannianMetric (𝓡 n) X}, InRealModuli g κ → ∃ W ∈ s,
        ∃ f : X ≃ₘ⟮𝓡 n,𝓡 n⟯ W.X, pullbackMetricCross W.g f = g := by
  obtain ⟨s,hs⟩ := lemma_2_6.{u} n κ
  refine ⟨s,?_⟩
  intro X _ _ _ _ _ g h
  obtain ⟨P⟩ := h.quotient
  let : ConnectedSpace X := P.surj.connectedSpace P.cover.continuous
  let Z : RealModel.{u} n κ := { X := X, g := g, member := h }
  obtain ⟨W,hw,e,he⟩ := hs Z
  obtain ⟨_,hg⟩ := Z.member.shrink
  obtain ⟨_,hh⟩ := W.member.shrink
  let : NeZero n := ⟨by have := Z.member.two_le; omega⟩
  obtain ⟨f,hf⟩ := DistanceCharts.diffeomorph_complete hg.complete hh.complete he
  refine ⟨W,hw,f,DistanceCharts.metric_complete hg.complete ?_⟩
  intro x y
  rw [hf]
  exact he x y

theorem RealFactor.isometry_of_eq_dim {k l : ℕ} (A : RealFactor.{u} k)
    (B : RealFactor.{v} l) (hd : k = l) (h : A.Isometric B) :
    ∃ f : A.X ≃ₘ⟮𝓡 k,𝓡 l⟯ B.X, pullbackMetricCross B.g f = A.g := by
  subst l
  rcases A.dim with hz | hk
  · let : Subsingleton A.X := singleton_of_dim_zero hz
    let : Subsingleton B.X := singleton_of_dim_zero hz
    obtain ⟨x⟩ := (inferInstance : Nonempty A.X)
    obtain ⟨y⟩ := (inferInstance : Nonempty B.X)
    let f : A.X ≃ₘ⟮𝓡 k,𝓡 k⟯ B.X :=
      ⟨⟨fun _ => y,fun _ => x,fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩,contMDiff_const,contMDiff_const⟩
    refine ⟨f,?_⟩
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    let : Subsingleton (EuclideanSpace ℝ (Fin k)) :=
      (Module.finrank_zero_iff (R := ℝ)).mp (by rw [finrank_euclideanSpace_fin,hz])
    have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin k)) _ _
    rw [hv,map_zero,map_zero]
  let : NeZero k := ⟨by omega⟩
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := DistanceCharts.diffeomorph he
  refine ⟨f,DistanceCharts.metric ?_⟩
  intro x y
  rw [hf]
  exact he x y

/-- The one threshold gives both dimensions and the Riemannian isometry.
It is chosen before the models, quotient groups, and marked points. -/
theorem lemma_2_13_smooth (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    (P : RealPresentation G) (Q : RealPresentation H),
    ∀ {x : M} {y : N} {ε : ℝ}, ε ≤ e → RealClose G x H y ε → P.k = Q.k ∧ P.m = Q.m ∧
      ∃ f : P.N.X ≃ₘ⟮𝓡 P.k,𝓡 Q.k⟯ Q.N.X, pullbackMetricCross Q.N.g f = P.N.g := by
  obtain ⟨a,ha,hiso⟩ := lemma_2_13.{u,v} n
  obtain ⟨b,hb,hdim⟩ := lemma_2_13_dimension.{u,v} n
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro X _ _ _ _ g Y _ _ _ _ h P Q x y ε he hxy
  obtain ⟨hk,hm⟩ := hdim P Q (he.trans (min_le_right _ _)) hxy
  exact ⟨hk,hm,P.N.isometry_of_eq_dim Q.N hk (hiso P Q (he.trans (min_le_left _ _)) hxy)⟩

end Paper
end AncientKRF
end
