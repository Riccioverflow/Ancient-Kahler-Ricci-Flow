import FullKRF.ComplementChart
import FullKRF.LeafDifferential

/-! # Isolating a chosen compact block in the whole space -/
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

open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

structure Placement (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (A : CompactBlock.{u}) where
  l : ℕ
  Z : Type u
  [top : TopologicalSpace Z]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin l)) Z]
  [smooth : IsManifold (𝓡 l) ∞ Z]
  [sep : T2Space Z]
  h : SmoothRiemannianMetric (𝓡 l) Z
  e : (A.X × Z) ≃ₘ⟮(𝓡 A.d).prod (𝓡 l),𝓡 n⟯ M
  metric : pullbackMetricCross G e = A.g.prod h
  hol : ∀ z x v, mfderiv (𝓡 A.d) (𝓡 n) (fun a => e (a,z)) x (A.J x v) =
      J (e (x,z)) (mfderiv (𝓡 A.d) (𝓡 n) (fun a => e (a,z)) x v)

attribute [instance] Placement.top Placement.charts Placement.smooth Placement.sep

namespace Placement
variable {A : CompactBlock.{u}}
omit [SigmaCompactSpace M]

def leaf (P : Placement G J A) : LeafProduct G where
  d := A.d
  X := A.X
  g := A.g
  l := P.l
  Z := P.Z
  h := P.h
  e := P.e
  metric := P.metric

omit [T2Space M] in
theorem holomorphic (P : Placement G J A) : P.leaf.Holomorphic A.J J :=
  fun q x v => P.hol (P.e.symm q).2 x v

universe v
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {I : ModelWithCorners ℝ E E} [I.Boundaryless]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold I ∞ Y] [T2Space Y]

def rechart (D : ComplementChart.{u,v} I Y)
    (H : SmoothRiemannianMetric I Y)
    (e : (A.X × Y) ≃ₘ⟮(𝓡 A.d).prod I,𝓡 n⟯ M)
    (he : pullbackMetricCross G e = A.g.prod H)
    (hj : ∀ z x v, mfderiv (𝓡 A.d) (𝓡 n) (fun a => e (a,z)) x (A.J x v) =
      J (e (x,z)) (mfderiv (𝓡 A.d) (𝓡 n) (fun a => e (a,z)) x v)) :
    Placement G J A where
  l := D.l
  Z := D.Y
  h := pullbackMetricCross H D.e
  e := ((Diffeomorph.refl (𝓡 A.d) A.X ∞).prodCongrCross D.e).trans e
  metric := by
    rw [← pullbackMetricCross_trans,he,pullbackMetricCross_prodCongrCross,pullbackMetricCross_refl]
  hol := fun z => hj (D.e z)

end Placement

end Paper
end AncientKRF
end
