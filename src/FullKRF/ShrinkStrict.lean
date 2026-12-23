import FullKRF.ShrinkRound
import FullKRF.PicStrict

/-! # Lemma 2.3 and the potential formula for strictly PIC₂ shrinkers in arbitrary dimension -/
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

open Isotropic Isotropic.Deform
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

omit [SigmaCompactSpace M] in
theorem ShrinkCover.strict_factor (P : ShrinkCover G f) (h : StrictPIC2 G) :
    StrictPIC2 P.C.g := by
  intro y u v hu
  let V := EuclideanSpace ℝ (Fin P.m)
  let p : P.C.X × V := (y,0)
  let I := (𝓡 P.k).prod (𝓡 P.m)
  let D : TangentSpace (𝓡 P.k) y →ₗ[ℝ] TangentSpace I p :=
    LinearMap.inl ℝ (EuclideanSpace ℝ (Fin P.k)) V
  let A := (mfderiv I (𝓡 n) P.projection p).toLinearMap
  refine h.restrict (A.comp D) ?_ ?_ u v hu
  · intro a b
    change (localPullMetric G P.projection P.localD).inner p (D a) (D b) = _
    rw [P.pull,SmoothRiemannianMetric.prod_inner]
    change P.C.g.inner y a b + (euclideanMetric (E := V)).inner 0 0 0 = _
    rw [map_zero,add_zero]
  intro a b c d
  have he : paperRm (localPullMetric G P.projection P.localD) p (D a) (D b) (D c) (D d) =
      paperRm G (P.projection p) (A (D a)) (A (D b)) (A (D c)) (A (D d)) := by
    rw [paperRm,metricRm04StandardAt_localPullMetric]
    rfl
  refine he.symm.trans ?_
  rw [P.pull,paperRm,paperRm,eq_inner_riem,eq_inner_riem,riemannOp_productMetric,
    SmoothRiemannianMetric.prod_inner]
  change -(P.C.g.inner y d (riemannOp (leviCivitaConnection P.C.g) y a b c) +
    (euclideanMetric (E := V)).inner 0 0 _) = _
  rw [map_zero,zero_apply,add_zero]

theorem lemma_2_3_strict [ConnectedSpace M] (h : RicciShrinker G f)
    (hp : StrictPIC2 G) : ∃ Q : RealPresentation G, Centered Q f := by
  obtain ⟨P⟩ := h.cover_splitting hp.weak
  obtain ⟨Q,_,hc⟩ := P.classify_strict (strict_iff.mpr (P.strict_factor hp))
  exact ⟨Q,hc⟩

end Paper
end AncientKRF
end
