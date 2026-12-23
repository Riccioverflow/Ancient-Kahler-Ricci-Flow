import FullKRF.RealData

/-! # Weak PIC, weak PIC₁, and nonnegative orthogonal bisectional curvature -/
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

/-- Orthogonality for the complex bilinear extension of the real metric. -/
def BilinearOrthogonal (G : SmoothRiemannianMetric (𝓡 n) M) (x : M)
    (u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x) : Prop :=
  G.inner x u.1 v.1 = G.inner x u.2 v.2 ∧ G.inner x u.1 v.2 + G.inner x u.2 v.1 = 0

/-- The first vector spans an isotropic direction orthogonal to the complex plane. -/
def WeakPIC1 (F : AncientFlow (𝓡 n) M) : Prop :=
  ∀ t ≤ 0, ∀ x : M, ∀ u v, BilinearOrthogonal (F.S.metric t) x u u →
    BilinearOrthogonal (F.S.metric t) x u v →
    ∃ r : ℝ, 0 ≤ r ∧ extendCurvature (paperRm (F.S.metric t) x) u v (starVec u) (starVec v) = r

/-- Test on totally isotropic planes. Dependent pairs have zero curvature. -/
def WeakPIC (F : AncientFlow (𝓡 n) M) : Prop :=
  ∀ t ≤ 0, ∀ x : M, ∀ u v, BilinearOrthogonal (F.S.metric t) x u u →
    BilinearOrthogonal (F.S.metric t) x u v → BilinearOrthogonal (F.S.metric t) x v v →
    ∃ r : ℝ, 0 ≤ r ∧ extendCurvature (paperRm (F.S.metric t) x) u v (starVec u) (starVec v) = r

/-- Restrict the bisectional test of Definition 3.1 to Hermitian-orthogonal pairs. -/
def OrthogonalBK (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M) : Prop :=
  ∀ t ≤ 0, ∀ x : M, ∀ u v, IsHol (J x) u → IsHol (J x) v →
    BilinearOrthogonal (F.S.metric t) x u (starVec v) →
    ∃ r : ℝ, 0 ≤ r ∧ extendCurvature (paperRm (F.S.metric t) x) u (starVec v) (starVec u) v = r

theorem WeakPIC2.pic1 (h : WeakPIC2 F) : WeakPIC1 F :=
  fun t ht x u v _ _ => h t ht x u v

theorem WeakPIC1.pic (h : WeakPIC1 F) : WeakPIC F :=
  fun t ht x u v hu huv _ => h t ht x u v hu huv

omit [SigmaCompactSpace M] [T2Space M] in
theorem hol_isotropic (h : IsKahler G J) (x : M)
    {u : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x} (hu : IsHol (J x) u) :
    BilinearOrthogonal G x u u ∧ BilinearOrthogonal G x (starVec u) (starVec u) := by
  have h₁ : J x u.1 = -u.2 := congrArg Prod.fst hu
  have h₂ : J x u.2 = u.1 := congrArg Prod.snd hu
  have he := h.orthogonal x u.2 u.2
  rw [h₂] at he
  have hf := h.orthogonal x u.1 u.2
  rw [h₁,h₂,map_neg,neg_apply] at hf
  refine ⟨⟨he,by linarith⟩,?_⟩
  simp only [BilinearOrthogonal,starVec,map_neg,neg_apply,neg_neg]
  exact ⟨he,by linarith⟩

theorem WeakPIC.orthogonalBK (h : WeakPIC F) (hJ : F.Kahler J) : OrthogonalBK F J := by
  intro t ht x u v hu hv huv
  have hu' := (hol_isotropic (hJ t ht) x hu).1
  have hv' := (hol_isotropic (hJ t ht) x hv).2
  simpa only [starVec,neg_neg,Prod.mk.eta] using h t ht x u (starVec v) hu' huv hv'

theorem orthogonalBK_or_pic (hJ : F.Kahler J) :
    OrthogonalBK F J ∨ WeakPIC F ↔ OrthogonalBK F J :=
  ⟨fun h => h.elim id (fun hp => hp.orthogonalBK hJ),Or.inl⟩

end Paper
end AncientKRF
end
