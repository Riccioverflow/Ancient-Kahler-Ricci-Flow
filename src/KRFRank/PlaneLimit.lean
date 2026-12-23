import KRFRank.LocalRicci
import KRFRank.LowerPlane
import KRFRank.Comparison

/-! # The rank criterion on a comparison neighborhood -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

open Sphere

variable {d : ℕ} {c : ℝ}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] [T2Space X]

omit [ConnectedSpace M] [SigmaCompactSpace M] in
theorem plane_pull {g : SmoothRiemannianMetric (𝓡 n) M} {q : SmoothRiemannianMetric (𝓡 n) X}
    {x : M} (D : PartialDiffeomorph (𝓡 n) (𝓡 n) M X ∞) (O : TopologicalSpace.Opens M)
    (hs : (O : Set M) ⊆ D.source)
    (hl : ∀ y ∈ O, ∀ v w, g.inner y v w = q.inner (D y)
      (mfderiv (𝓡 n) (𝓡 n) D y v) (mfderiv (𝓡 n) (𝓡 n) D y w))
    (hx : x ∈ O) {a : ℝ} (hp : LowerPlane q (D x) d a) : LowerPlane g x d a := by
  obtain ⟨L,hi,hL⟩ := hp
  let A := (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ D
    (hs hx)).mfderivToContinuousLinearEquiv (by decide)
  let W := A.symm.toLinearEquiv.toLinearMap.comp L
  refine ⟨W,A.symm.injective.comp hi,?_⟩
  intro v
  have he : mfderiv (𝓡 n) (𝓡 n) D x (W v) = L v := A.apply_symm_apply (L v)
  have hr := ricci_chart_pullback g q D O hs hl ⟨x,hx⟩ (W v) (W v)
  change ricciTensor g x (W v) (W v) = _ at hr
  rw [hl x hx,hr]
  change a * q.inner (D x) (mfderiv (𝓡 n) (𝓡 n) D x (W v))
    (mfderiv (𝓡 n) (𝓡 n) D x (W v)) ≤ ricciTensor q (D x)
    (mfderiv (𝓡 n) (𝓡 n) D x (W v)) (mfderiv (𝓡 n) (𝓡 n) D x (W v))
  rw [he]
  exact hL v

omit [ConnectedSpace M] in
theorem Blowdown.plane_limit (h : Blowdown F J κ p ht P B u V) {a : ℝ} (ha : 0 < a)
    (hp : ∀ᶠ i in atTop, LowerPlane ((F.dilate (ht i)).metric 0) p d a) :
    LowerPlane P.metric P.basepoint d (a/4) := by
  obtain ⟨σ,G,D,hσ,hG,he,hD⟩ := h.comparisons
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) P.M
  let x := P.basepoint
  have hu : IsCompact ({x} : Set P.M) := isCompact_singleton
  obtain ⟨K,hK,hi,_⟩ := exists_compact_between hu isOpen_univ (subset_univ _)
  obtain ⟨i,hp',⟨hd,hm⟩,hr⟩ := ((hσ.tendsto_atTop.eventually hp).and
    (((hD K hK).2).and (compare_scaled hG hu ha))).exists
  let O : TopologicalSpace.Opens P.M := ⟨interior K,isOpen_interior⟩
  rw [← he i] at hp'
  have hl := plane_pull (g := G i) (D i) O (interior_subset.trans hd)
    (fun y hy => (hm y (interior_subset hy)).2) (hi (mem_singleton x)) hp'
  obtain ⟨L,hL,hp''⟩ := hl
  refine ⟨L,hL,?_⟩
  intro v
  by_cases hz : L v = 0
  · rw [hz]
    simp
  exact ((hr x (mem_singleton x) (L v) hz).1 (hp'' v)).le

end Backward
end AncientKRF
end
