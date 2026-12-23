import KRFRank.Blowdown
import KRFRank.Descent
import KRFRank.NoPlane
import KRFSphere.Kernel
import KRFSphere.Positive

/-! # Geometry and compactness of the marked shrinking limit -/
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


open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

/-- In the compact case the comparisons become global diffeomorphisms. -/
theorem Blowdown.global_comparisons (h : Blowdown F J κ p ht P B u V) [CompactSpace M] :
    ∃ (σ : ℕ → ℕ) (G : ℕ → SmoothRiemannianMetric (𝓡 n) P.M),
      StrictMono σ ∧ MetricCInfConvergenceOnCompacts G P.metric P.metric ∧
      ∀ᶠ i in atTop, ∃ e : P.M ≃ₘ⟮𝓡 n,𝓡 n⟯ M, e P.basepoint = p ∧
        (∀ x v, mfderiv (𝓡 n) (𝓡 n) e x (V i x v) =
          J (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)) ∧
        pullbackMetricCross ((F.dilate (ht (σ i))).metric 0) e = G i := by
  let : CompactSpace P.M := h.compact.mpr inferInstance
  let : Nonempty P.M := ⟨P.basepoint⟩
  obtain ⟨σ,G,D,hσ,hG,hp,hd⟩ := h.comparisons
  refine ⟨σ,G,hσ,hG,?_⟩
  filter_upwards [(hd univ isCompact_univ).2] with i hi
  obtain ⟨e,he⟩ := onto_compact (D i) hi.1
  refine ⟨e,?_,?_,?_⟩
  · rw [he,hp i]
  · rw [he]
    exact fun x => (hi.2 x (mem_univ x)).1
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricCross_inner,he]
    exact ((hi.2 x (mem_univ x)).2 v w).symm

theorem Blowdown.simply [CompactSpace M] (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) : SimplyConnectedSpace P.M := by
  let : SimplyConnectedSpace M := hs.simply_of_compact
  obtain ⟨_,_,_,_,ha⟩ := h.global_comparisons
  obtain ⟨_,e,_⟩ := ha.exists
  exact e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- Full Ricci rank at even one point of this limit characterizes compactness
of the original solution, without assuming a lower bound on the Ricci tensor. -/
theorem Blowdown.compact_iff_rank (h : Blowdown F J κ p ht P B u V) (hs : F.KappaSolution J κ)
    (x : P.M) : CompactSpace M ↔ n ≤ ricciRank P.metric x := by
  have a := h.shrinker
  let : ConnectedSpace P.M := a.connected
  have hr := Sphere.parallel_ricci_kernel a.soliton a.kahler a.bk
  have hdim := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  constructor
  · intro hc
    let : CompactSpace P.M := h.compact.mpr hc
    let : SimplyConnectedSpace P.M := h.simply hs
    exact hdim.ge.trans (hr.compact_rank a.kahler a.bk a.complete x)
  · intro hd
    apply h.compact.mp
    apply a.compact_of_positive
    intro y
    exact (a.kahler.rank_positive_iff y (a.bk y)).mp (hdim.le.trans (hd.trans_eq (hr.rank x y)))

end Backward
end AncientKRF
end
