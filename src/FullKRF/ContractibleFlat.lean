import FullKRF.NestedWindows
import FullKRF.CoreUniform
import FullKRF.RealFlatFlow

/-! # Theorem 2.15 for all contractible manifolds, without a dimension restriction -/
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
namespace Paper
open RealBackward
namespace Soul
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle


open Set
variable {p : M} {W R : ℝ}

/-- Every sufficiently late image of a simply connected test space
in the small ball contracts inside a ball of fixed rescaled radius. -/
theorem vanish_late [ContractibleSpace M] (h : RealKappa F κ) (hi : F.IsTypeI)
    (hn : Nonflat F) (p : M) (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop,
      Vanishes X (windowBall F p (2*width hi+1) i) (windowBall F p D i) := by
  let R := 2*width hi+1
  have hw := width_nonneg hi
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨D,_,hm⟩ := eventually_move h hi hn p (by positivity : 0 < 2*R) X
  obtain ⟨L,hL,hd,hu,he,hs⟩ := windows h hi hn p D
  refine ⟨L,hL,eventually_vanishes X (windowBall F p R) (windowBall F p L)
    (window_compact F p R) hu he ?_⟩
  filter_upwards [hm] with i hmove
  exact hmove.mono (hs R hr i) subset_rfl (ball_mono hd)

end Soul

open Soul DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}


variable [ContractibleSpace M]

/-- The key obstruction in Theorem 2.15. A nonflat limit has a compact
slice which cannot be contracted in the model, whereas a contraction of the
ambient manifold and the rescaled distance bounds force such a contraction. -/
theorem flat_of_contractible (h : RealKappa F κ) (hi : F.IsTypeI) :
    ¬ Nonflat F := by
  intro hn
  have hdim := hn.two_le
  let : NeZero n := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨c,⟨C⟩⟩ := core_seed h hi hn p clock_pos clock_large
  obtain ⟨D,hD,hv⟩ := vanish_late h hi hn p C.X
  have hs := survives_on_sequence c (p := p) (fun _ => rfl) (width_nonneg hi) C hD
  obtain ⟨_,hno,hyes⟩ := (hs.and ((increasing c).tendsto_atTop.eventually hv)).exists
  exact hno hyes

theorem theorem_2_15_contractible (h : RealKappa F κ) (hi : F.IsTypeI) (p : M) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n,𝓡 n⟯ M, e 0 = p ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = euclideanMetric :=
  FlatModel.global h.nc (flat_of_contractible h hi) p

theorem theorem_1_2_contractible (h : RealKappa F κ) (hi : F.IsTypeI) :
    ∃ P : RealFlowCover F, P.k = 0 ∧ Subsingleton (coveringDeckGroup P.projection) :=
  theorem_1_2_flat h.nc (flat_of_contractible h hi)

end Paper
end AncientKRF
end
