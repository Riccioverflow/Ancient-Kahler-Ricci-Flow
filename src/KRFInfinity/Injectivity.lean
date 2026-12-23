import KRFInfinity.Pointed
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

universe u
namespace AncientKRF
namespace Infinity
variable {n : ℕ} [NeZero n]
attribute [local instance] Eternal.rankPos
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {J : TangentJ (𝓡 n) M} {κ A : ℝ}
theorem Train.inj (B : Train J κ) (ha : 0 < A) :
    Nonempty (FlowScaleInjectivityBound (B.pointed ha)) := by
  have hk := ((B.window 0).nc 0).1
  have hq := B.pos
  let v := κ * (Real.sqrt B.Q)^n
  let C := 2 * (n : ℝ)^2 * B.Q⁻¹ + 1
  have hv : 0 < v := by unfold v; positivity
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨ρ,hρ,h⟩ := Bounds.exists_uniform_injectivityRadius_of_base_ball_volume.{u}
    n (Nat.pos_of_ne_zero (NeZero.ne n)) (Real.sqrt_pos.mpr hq) hv zero_lt_one hC
  refine ⟨⟨ρ,hρ,?_⟩⟩
  intro i
  let P := ((B.pointed ha).atZero).obj i
  have hz : (0 : ℝ) ∈ (B.pointed ha).D.carrier := ⟨neg_neg_of_pos ha, ha⟩
  apply h P ((B.complete ha).complete_on i 0 hz)
  · have vol := ((B.window i).nc 0).volume (B.center i) (Real.sqrt_pos.mpr hq)
      (fun y _ => by rw [Real.sq_sqrt hq.le,one_div]; exact (B.bound i 0 y).2)
    rw [finrank_euclideanSpace_fin] at vol
    exact vol
  · intro x _
    have bound := B.curvature i 0 x
    rw [finrank_euclideanSpace_fin] at bound
    exact bound.trans (le_add_of_nonneg_right zero_le_one)
  · change riemannianEDistOf ((B.term i).metric 0) (B.center i) (B.center i) < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr zero_lt_one

end Infinity
end AncientKRF
