import KRFBackward.Convergence

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Train F J κ)

variable {B} (c : Seed B)

theorem rm_converges (t : ℝ) (ht : t < 1) (x : (space c).M) :
    Tendsto (fun i => rmNorm ((B.term (index c i)).metric t) (compare c i x))
      atTop (𝓝 (rmNorm (metric c t) x)) := by
  obtain ⟨j,hj⟩ := covers t ht
  obtain ⟨f,hf,he⟩ := factor c j
  rw [metric_eq c j hj]
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_) (((row c j).riemann t hj x).comp hf.tendsto_atTop)
  let val := fun k => rmNorm ((B.term (c.compactness.subseq k)).metric t) ((maps c).map k x)
  exact congrArg val (he i).symm

theorem scalar_converges (t : ℝ) (ht : t < 1) (x : (space c).M) :
    Tendsto (fun i => (B.term (index c i)).scalar t (compare c i x))
      atTop (𝓝 (metricScalarAt (metric c t) x)) := by
  obtain ⟨j,hj⟩ := covers t ht
  obtain ⟨C,φ,_,H,h⟩ := smooth_tail c j
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_) (H.scalar_converges t hj x)
  let f : (space c).M → M := H.spatial.maps.map i
  have hm : f = compare c (i+j) := (h i).2.2.2
  change (C.term (φ i)).scalar t (f x) = (B.term (index c (i+j))).scalar t (compare c (i+j) x)
  rw [(h i).2.2.1, hm]

theorem pinching (t : ℝ) (ht : t < 1) (x : (space c).M) :
    rmNorm (metric c t) x ≤ 2 * (n : ℝ)^2 * metricScalarAt (metric c t) x := by
  apply le_of_tendsto_of_tendsto (rm_converges c t ht x)
    ((scalar_converges c t ht x).const_mul (2 * (n : ℝ)^2))
  filter_upwards with i
  have est := (pointwise_pinching (B.kahler (index c i) ht) (compare c i x)
    (B.bk (index c i) ht (compare c i x))).2
  rw [finrank_euclideanSpace_fin] at est
  exact est

theorem bounded (t : ℝ) (ht : t < 1) (x : (space c).M) :
    rmNorm (metric c t) x ≤ B.C / (1-t) := by
  apply le_of_tendsto (rm_converges c t ht x)
  exact Eventually.of_forall fun i => B.curvature (index c i) t ht (compare c i x)

theorem at_mark :
    Tendsto (fun i => B.T (index c i) * F.S.scalar (-B.T (index c i)) (B.p (index c i)))
      atTop (𝓝 (metricScalarAt (metric c 0) (space c).basepoint)) := by
  refine (scalar_converges c 0 zero_lt_one (space c).basepoint).congr'
    (Eventually.of_forall (fun i => ?_))
  rw [centered,Train.term,F.dilate_scalar,zero_sub,mul_neg_one]

end Backward
end AncientKRF
