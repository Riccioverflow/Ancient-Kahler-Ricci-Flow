import FullKRF.RealSphereReduction
import FullKRF.SphereFactor
import FullKRF.SpherePositive
import FullKRF.RealFourFlow

/-! # The real classification in every dimension, including the weak PIC₁ corollary -/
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

open Isotropic.Deform

theorem RealFactor.sphere_strict (N : RealFactor.{u} n) (hn : 2 ≤ n)
    (e : N.X ≃ₜ Smith.StdSphere n) : StrictPIC2 N.g := by
  intro p u v h
  obtain ⟨k,hk,hR⟩ := N.sphere_curvature hn e p
  exact strict_at_space_form p hk hR u v h

theorem RealFactor.Boundary.no_sphere {N : RealFactor.{u} n} (h : N.Boundary)
    (hn : 2 ≤ n) (e : N.X ≃ₜ Smith.StdSphere n) : False := by
  obtain ⟨p,u,v,hb,hz,_⟩ := h.null
  exact (N.sphere_strict hn e p u v hb).ne hz.symm

/-- In all dimensions the strict ancient case cannot have a boundary limit. -/
theorem RealLeaf.Obstruction.impossible {P : RealLeaf.{u} n} (h : P.Obstruction) : False := by
  obtain ⟨N,hN,⟨e⟩⟩ := h.spherical_boundary
  exact hN.no_sphere (le_trans (by decide : 2 ≤ 4) h.dim) e.toHomeomorph

theorem RealKappa.classification [ConnectedSpace M] (h : RealKappa F κ) (hi : F.IsTypeI) :
    Nonempty (RealFlowCover F) := by
  by_contra hf
  obtain ⟨_,_,_,_,hP⟩ := h.reduction hi hf
  exact hP.impossible

/-- Revised Theorem 2.10. The Euclidean factor is zero. -/
theorem theorem_2_10 [ConnectedSpace M] [CompactSpace M] (h : RealKappa F κ) (hi : F.IsTypeI) :
    ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0 := by
  obtain ⟨P⟩ := h.classification hi
  have hz := P.compact_iff.mp inferInstance
  have hd := P.dim
  exact ⟨P,by omega,hz⟩

/-- Revised Theorem 2.15. The covering is trivial and its inverse gives one
isometric splitting for all times, including time zero. -/
theorem theorem_2_15 [SimplyConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) :
    ∃ P : RealFlowCover F, 0 < P.m ∧
      ∃ e : (P.N.X × EuclideanSpace ℝ (Fin P.m)) ≃ₘ⟮(𝓡 P.k).prod (𝓡 P.m),𝓡 n⟯ M,
      (∀ x, e x = P.projection x) ∧
      ∀ t ≤ (0:ℝ), ∀ x v w, (pullbackMetricCross (F.S.metric t) e).inner x v w =
        P.N.g.inner x.1 v.1 w.1 - 2*t * ricciTensor P.N.g x.1 v.1 w.1 +
          (euclideanMetric (E := EuclideanSpace ℝ (Fin P.m))).inner x.2 v.2 w.2 := by
  obtain ⟨P⟩ := h.classification hi
  exact ⟨P,Nat.pos_of_ne_zero (fun hz =>
    (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)) (P.compact_iff.mpr hz)),
    P.trivial_cover⟩

/-- Revised Theorem 1.2. Completeness and the ancient equation are in AncientFlow.
Type I supplies the uniform curvature bound in Definition 2.1(iv). -/
theorem theorem_1_2 [ConnectedSpace M] (hp : WeakPIC2 F) (hi : F.IsTypeI)
    (hn : F.Noncollapsed κ) : Nonempty (RealFlowCover F) :=
  (realKappa_of_typeI hp hi hn).classification hi

/-- Revised Corollary 2.16, without imposing weak PIC₂ as a hypothesis. -/
theorem corollary_2_16 [ConnectedSpace M] (hp : WeakPIC1 F) (hi : F.IsTypeI)
    (hn : F.Noncollapsed κ) : Nonempty (RealFlowCover F) :=
  theorem_1_2 hp.pic2 hi hn

end Paper
end AncientKRF
end
