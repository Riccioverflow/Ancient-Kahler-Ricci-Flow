import FullKRF.RealHermitian
import FullKRF.Paper11

/-! # Definition 3.4 in the revised paper, including the canonical ancient flow -/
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
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 110000

/-- A compact Hermitian symmetric factor carrying its canonical ancient flow.
The definition leaves its fundamental group and the rank of its Ricci tensor open. -/
structure HermitianFactor (k : ℕ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin (2*k))) X]
  [smooth : IsManifold (𝓡 (2*k)) ∞ X]
  [separated : T2Space X]
  [sigma : SigmaCompactSpace X]
  flow : AncientFlow (𝓡 (2*k)) X
  complex : TangentJ (𝓡 (2*k)) X
  symmetric : CompactHermitianSymmetric flow complex
  canonical : ∀ t ≤ 0, ∀ x (v w : TangentSpace (𝓡 (2*k)) x),
    (flow.S.metric t).inner x v w = (flow.S.metric 0).inner x v w -
      2*t * ricciTensor (flow.S.metric 0) x v w

attribute [instance] HermitianFactor.top HermitianFactor.charts HermitianFactor.smooth
  HermitianFactor.separated HermitianFactor.sigma

variable {k m : ℕ}

instance (A : HermitianFactor.{u} k) : CompactSpace A.X := A.symmetric.1
instance (A : HermitianFactor.{u} k) : ConnectedSpace A.X := A.symmetric.2.1

/-- One fixed biholomorphism realizes the split flow. The strict inequality
on k records the positive dimension of the Euclidean factor. -/
structure KahlerPresentation (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M) (m : ℕ) where
  dim : n = 2*m
  k : ℕ
  lt : k < m
  A : HermitianFactor.{u} k
  e : (A.X × CSpace (m-k)) ≃ₘ⟮(𝓡 (2*k)).prod 𝓘(ℝ,CSpace (m-k)),𝓡 n⟯ M
  holomorphic : ∀ x v, mfderiv ((𝓡 (2*k)).prod 𝓘(ℝ,CSpace (m-k))) (𝓡 n) e x
    (Cover.modelRotation A.complex (m-k) x v) =
      J (e x) (mfderiv ((𝓡 (2*k)).prod 𝓘(ℝ,CSpace (m-k))) (𝓡 n) e x v)
  metric : ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e =
    (A.flow.S.metric t).prod (euclideanMetric (E := CSpace (m-k)))

/-- Membership in N(m,κ) for a given metric and complex structure. Scalar
curvature one excludes flatness. Noncollapse uses Definition 2.1 on every slice. -/
def InKahlerModels (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (m : ℕ) (κ : ℝ) : Prop :=
  (∀ x, metricScalarAt G x = 1) ∧
    ∃ F : AncientFlow (𝓡 n) M, F.S.metric 0 = G ∧ F.Kahler J ∧ F.Noncollapsed κ ∧
      Nonempty (KahlerPresentation F J m)

namespace KahlerPresentation
variable (P : KahlerPresentation F J m)

include P in
theorem noncompact : NoncompactSpace M := by
  have hl := P.lt
  let : NeZero (m-P.k) := ⟨by omega⟩
  apply not_compactSpace_iff.mp
  intro hm
  let D := CSpace (m-P.k)
  let q : M → D := Prod.snd ∘ P.e.symm
  have hq : Continuous q := continuous_snd.comp P.e.symm.continuous
  obtain ⟨x⟩ := (inferInstance : Nonempty P.A.X)
  have hs : Function.Surjective q := fun z => ⟨P.e (x,z),by simp [q]⟩
  have hc := isCompact_range hq
  rw [hs.range_eq] at hc
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace D)) (isCompact_univ_iff.mp hc)

theorem scalar (ht : t ≤ 0) (z : P.A.X × CSpace (m-P.k)) :
    F.S.scalar t (P.e z) = P.A.flow.S.scalar t z.1 := by
  have he : localPullMetric (F.S.metric t) P.e P.e.isLocalDiffeomorph =
      pullbackMetricCross (F.S.metric t) P.e := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    rfl
  change metricScalarAt (F.S.metric t) (P.e z) = _
  rw [← metricScalarAt_localPull _ _ P.e.isLocalDiffeomorph,he,P.metric t ht,
    metricScalarAt_productMetric,euclideanMetric_scalarCurvature,add_zero]
  rfl

include P in
theorem scalar_constant (ht : t ≤ 0) (x y : M) : F.S.scalar t x = F.S.scalar t y := by
  obtain ⟨a,rfl⟩ := P.e.surjective x
  obtain ⟨b,rfl⟩ := P.e.surjective y
  refine (P.scalar ht a).trans (Eq.trans ?_ (P.scalar ht b).symm)
  exact (symmetry_of_hermitian P.A.symmetric ht).scalar a.1 b.1

end KahlerPresentation

end Paper
end AncientKRF
end
