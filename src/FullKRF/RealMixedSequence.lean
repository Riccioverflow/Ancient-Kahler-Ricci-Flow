import FullKRF.RealTests
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedIntrinsicTimeJets

/-! # The same pointed dilations in the original negative time coordinate -/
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

open RealBackward
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {B : Train F κ}

/-- Undo the time translation in the compactness construction. -/
def blowdownFlow (B : Train F κ) (i : ℕ) : SolutionFamily (I := 𝓡 n) (M := M) :=
  ⟨fun t => (B.term i).metric (t+1)⟩

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] in
theorem blowdownFlow_solves (B : Train F κ) (i : ℕ) :
    RicciFlow.IsSolutionOn (blowdownFlow B i)
      (RealTimeInterval.infiniteOpen 0 (-1) (by norm_num)) := by
  have he : blowdownFlow B i = F.zoom 0 (inv_pos.mpr (B.pos i)) := by
    unfold blowdownFlow Train.term AncientFlow.dilate AncientFlow.zoom
    congr 1
    funext t
    simp only [div_inv_eq_mul,add_mul,one_mul,zero_add]
    rw [show -B.T i + (t * B.T i + B.T i) = t * B.T i by ring]
  rw [he]
  have htime (t : ℝ) (ht : t < 0) : 0 + t/(B.T i)⁻¹ < 0 := by
    rw [zero_add,div_inv_eq_mul]
    exact mul_neg_of_neg_of_pos ht (B.pos i)
  apply RicciFlow.isSolutionOn_of_joint_metric
    (RealTimeInterval.infiniteOpen 0 (-1) (by norm_num))
    (uniqueDiffOn_Iio 0) _
    (F.zoom_smooth 0 (inv_pos.mpr (B.pos i)) _ (fun t ht => (htime t ht).le))
  intro s hs x v w
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact (F.zoom_equation 0 (inv_pos.mpr (B.pos i)) (htime s hs) x v w).hasDerivWithinAt

def blowdownSeq (B : Train F κ) : PointedFlowSeq.{u} (𝓡 n) :=
  ⟨RealTimeInterval.infiniteOpen 0 (-1) (by norm_num),
    fun i => { M := M, basepoint := B.p i, S := blowdownFlow B i,
               isSolution := blowdownFlow_solves B i }⟩

def blowdownMaps (c : Seed B) : PointedCGHMaps (blowdownSeq B) (space c) (index c) :=
  ⟨changeOfSpace c, (maps c).source_exhausts.comp_subseq (diag_mono c),
   fun i => (maps c).base_mem (diag c i),centered c⟩

theorem blowdown_spatial (c : Seed B) (bf : BumpFamily (blowdownMaps c))
    (hs : SourceIsSigmaCompact (blowdownMaps c)) {a b : ℝ} (hb : b < 0)
    (K : Set (space c).M) (hK : IsCompact K) (r : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a b, metricDerivNormSupOn K r
      (gSeqExt (blowdownMaps c) (space c).metric bf hs i t) ((limit c).metric t)
      (space c).metric < η := by
  obtain ⟨N,hN⟩ := bf.grow_cover K hK
  have hc := (full c).smooth_convergence K hK r (a+1) (b+1) (time_shift hb) η hη
  apply eventually_atTop.mp
  filter_upwards [hc,eventually_ge_atTop N] with i hi hi' t ht
  have hr := hi.2 (t+1) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have he := restrictPullback_derivNormSupOn_eq (blowdownMaps c) (space c).metric bf hs i K r
    t ((limit c).metric t) (limit c).metric rfl (hN _ hi')
  rw [← he]
  exact hr

end Paper
end AncientKRF
end
