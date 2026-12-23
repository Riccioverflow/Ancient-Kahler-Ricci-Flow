import KRFShrinker.LimitSlope
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl

/-! # Monotonicity of the limit quadratic forms on the entire backward interval -/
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
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

variable (c : Seed B) {r u : ℝ}

private theorem inner_limit (hr : 0 < r) (x : (space c).M)
    (v : TangentSpace (𝓡 n) x) :
    Tendsto (fun i => ((B.term (index c i)).metric (-r+1)).inner (compare c i x)
      (mfderiv (𝓡 n) (𝓡 n) (compare c i) x v) (mfderiv (𝓡 n) (𝓡 n) (compare c i) x v))
      atTop (𝓝 (((limit c).metric (-r)).inner x v v)) := by
  have hi : StrictMono (id : ℕ → ℕ) := strictMono_id
  obtain ⟨C,hC⟩ := ratio_convergence c hr hi
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hC i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric _ i
  have h := C.tendsto_pullback_inner href x v v
  have hs := h.const_mul r
  simp only [ratio_metric c hr,ratioPoint,id_eq] at hs
  change Tendsto (fun i => r * (r⁻¹ * ((B.term (index c i)).metric (-r+1)).inner
      (compare c i x) (mfderiv (𝓡 n) (𝓡 n) (compare c i) x v)
      (mfderiv (𝓡 n) (𝓡 n) (compare c i) x v))) atTop
      (𝓝 (r * (r⁻¹ * ((limit c).metric (-r)).inner x v v))) at hs
  simp only [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at hs
  exact hs

theorem limit_inner_le (hr : 0 < r) (hru : r ≤ u)
    (x : (space c).M) (v : TangentSpace (𝓡 n) x) :
    ((limit c).metric (-r)).inner x v v ≤ ((limit c).metric (-u)).inner x v v := by
  apply le_of_tendsto_of_tendsto (inner_limit c hr x v) (inner_limit c (hr.trans_le hru) x v)
  filter_upwards [] with i
  have hT := B.pos (index c i)
  simp only [Train.term,F.dilate_metric,add_sub_cancel_right,scaleMetric_inner]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hT).le
  have hle := mul_le_mul_of_nonneg_left (neg_le_neg hru) hT.le
  have h0 := mul_nonpos_of_nonneg_of_nonpos hT.le (neg_nonpos.mpr hr.le)
  exact inner_mono B.sol _ _ (hle.trans h0) h0 hle

theorem reference_le {r : ℝ} (hr : r ∈ Icc (1/2 : ℝ) 2)
    (x : (space c).M) (v : TangentSpace (𝓡 n) x) :
    (reference c).inner x v v ≤ ((limit c).metric (0-r)).inner x v v := by
  rw [zero_sub]
  exact limit_inner_le c (by norm_num) hr.1 x v

theorem reference_complete : RiemannianMetricComplete (reference c) :=
  (full c).complete _ (by norm_num)

end Backward
end AncientKRF
end
