import FullKRF.RealBoundary
import FullKRF.RealReduction
import FullKRF.RealFourFlow

/-! # Reduction of a compact exception to a smooth deformation of a symmetric metric -/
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
open RealBackward DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
open Isotropic.Deform

open Isotropic.Deform.Jacobi Symmetry

structure RealFactor.Boundary (N : RealFactor.{u} n) : Prop where
  pic : ∀ x, PIC2 (paperRm N.g x)
  null : HasComplexNullPlane N.g
  missing : ∀ x, ¬ RotationHolonomy N.g x
  approx : ApproximatedByStrict N.g

theorem RealLeaf.Obstruction.nonflat {P : RealLeaf.{u} n} (h : P.Obstruction) :
    Nonflat P.flow := by
  let : CompactSpace P.X := h.compact
  obtain ⟨_,hn⟩ := h.nc
  have hd := h.dim
  obtain ⟨y,hy⟩ := (hn 0 le_rfl).exists_positive
    (by rw [finrank_euclideanSpace_fin]; omega)
  exact ⟨0,le_rfl,y,fun hz => hy.ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ hz)⟩

theorem RealLeaf.Obstruction.boundary {P : RealLeaf.{u} n} (h : P.Obstruction) :
    ∃ N : RealFactor.{u} n, N.Boundary ∧ Nonempty (N.X ≃ₘ⟮𝓡 n,𝓡 n⟯ P.X) := by
  let : CompactSpace P.X := h.compact
  obtain ⟨κ,hn⟩ := h.nc
  have hk := realKappa_of_typeI P.pic P.typeI hn
  have hd := h.nonflat.two_le
  obtain ⟨p⟩ := (inferInstance : Nonempty P.X)
  obtain ⟨K,hp,hu,hnz,htan,c,hc⟩ := lemma_2_9_ii hk P.typeI h.nonflat p _
    tendsto_natCast_atTop_atTop
  let : CompactSpace (space c).M := compact_moving_limit c hd
  obtain ⟨_,e,_⟩ := (diffeo_of_compact_limit c inferInstance).exists
  obtain ⟨hs,hg,he,_⟩ := symmetric_blowdown c hd hc
  let : SimplyConnectedSpace (space c).M := hs
  let N : RealFactor.{u} n := ⟨(space c).M,metric c 0,hg,he⟩
  obtain ⟨hx,hw,hm⟩ := nonstrict_blowdown c hc h.varies
  exact ⟨N,⟨hw,hx,hm,approximated_blowdown c hd (fun _ ht => h.strict ht)⟩,⟨e⟩⟩

theorem RealKappa.static_reduction [ConnectedSpace M] (h : RealKappa F κ) (hi : F.IsTypeI)
    (hf : ¬ Nonempty (RealFlowCover F)) :
    ∃ d, 4 ≤ d ∧ d ≤ n ∧ (d = n → CompactSpace M) ∧ ∃ N : RealFactor.{u} d, N.Boundary := by
  obtain ⟨d,hd,hc,P,hP⟩ := h.reduction hi hf
  obtain ⟨N,hN,_⟩ := hP.boundary
  exact ⟨d,hP.dim,hd,hc,N,hN⟩

end Paper
end AncientKRF
end
