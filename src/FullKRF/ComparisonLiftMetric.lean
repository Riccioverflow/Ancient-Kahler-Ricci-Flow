import FullKRF.ComparisonStretch
import DifferentialGeometry.Topology.Covering.SmoothLift
import DifferentialGeometry.Geometry.Metric.Distance.Lipschitz

/-! # Transfer of the two-point distance estimates to comparison lifts -/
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
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {P : RealPresentation G} {Q : RealPresentation H}
    {x : M} {y : N} {p : P.V} {q : Q.V} {ε r s : ℝ}
    {C : PointedComparison G x H y ε}

namespace RealPresentation

theorem lift_quad (P : RealPresentation G)
    {D T Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace T] {I : ModelWithCorners ℝ D T}
    [TopologicalSpace Z] [ChartedSpace T Z] [IsManifold I ∞ Z]
    {U : TopologicalSpace.Opens M} {f : Z → P.N.total P.m} {u : Z → U}
    (hf : ContMDiff I ((𝓡 P.k).prod (𝓡 P.m)) ∞ f) (hu : ContMDiff I (𝓡 n) ∞ u)
    (he : P.projection ∘ f = Subtype.val ∘ u) (z : Z) (v : TangentSpace I z) :
    (P.N.bar P.m).inner (f z)
      (mfderiv I ((𝓡 P.k).prod (𝓡 P.m)) f z v)
      (mfderiv I ((𝓡 P.k).prod (𝓡 P.m)) f z v) =
    (G.restrictOpen U).inner (u z) (mfderiv I (𝓡 n) u z v) (mfderiv I (𝓡 n) u z v) := by
  have h := congrArg (fun ψ : Z → M =>
    G.inner (ψ z) (mfderiv I (𝓡 n) ψ z v) (mfderiv I (𝓡 n) ψ z v)) he
  rw [mfderiv_comp_apply z (P.localD.contMDiff.mdifferentiableAt (by decide))
      (hf.mdifferentiableAt (by decide)),
    mfderiv_comp_apply z ((contMDiff_subtype_val (I := 𝓡 n) (U := U) (n := ∞)).mdifferentiableAt
      (by decide)) (hu.mdifferentiableAt (by decide)),mfderiv_subtype_val_apply] at h
  rw [← P.pull,localPullMetric_inner,SmoothRiemannianMetric.restrictOpen_inner]
  exact h

theorem lift_distance {U : TopologicalSpace.Opens (P.N.total P.m)} [PreconnectedSpace U]
    {u : U → C.U} (hu : ContMDiff ((𝓡 P.k).prod (𝓡 P.m)) (𝓡 n) ∞ u)
    (he : P.projection ∘ (Subtype.val : U → P.N.total P.m) = Subtype.val ∘ u)
    (f : ContinuousMap U (Q.N.total Q.m))
    (hf : Q.projection ∘ f = Subtype.val ∘ C.φ ∘ u)
    {L : ℝ} (hp : 0 ≤ L) (hs : C.Stretch L) (z w : U) :
    riemannianEDistOf (Q.N.bar Q.m) (f z) (f w) ≤ ENNReal.ofReal L *
      riemannianEDistOf ((P.N.bar P.m).restrictOpen U) z w := by
  have hc := C.φ.contMDiff.comp hu
  have hsub := (contMDiff_subtype_val (I := 𝓡 n) (U := C.V) (n := ∞)).comp hc
  have hd := DifferentialGeometry.Topology.contMDiff_of_lift_through_localDiffeomorph
    Q.localD hsub f (fun z => congrFun hf z)
  apply Metric.edist_le_mul_edist_of_mfderiv_norm_le hd hp _ z w
  intro a v
  apply le_trans (b := Real.sqrt (L^2 * (((P.N.bar P.m).restrictOpen U).inner a v v)))
  · apply Real.sqrt_le_sqrt
    have h := hs (u a) (mfderiv ((𝓡 P.k).prod (𝓡 P.m)) (𝓡 n) u a v)
    have h₁ := P.lift_quad (contMDiff_subtype_val (U := U)) hu he a v
    rw [mfderiv_subtype_val_apply] at h₁
    rw [SmoothRiemannianMetric.restrictOpen_inner,h₁,Q.lift_quad hd hc hf a v]
    rw [PointedComparison.pulled,pullbackMetricCross_inner] at h
    rw [mfderiv_comp_apply a (C.φ.contMDiff.mdifferentiableAt (by decide))
      (hu.mdifferentiableAt (by decide))]
    exact h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp]

end RealPresentation

end Paper
end AncientKRF
end
