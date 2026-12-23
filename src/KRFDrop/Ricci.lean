import KRFDrop.Forms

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
namespace AtInfinity
open scoped Eternal
open Infinity
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Train J κ)

variable {B} (c : Seed B)

open LinearLimit

def ricForm {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) ∞ X] [T2Space X] (g : SmoothRiemannianMetric (𝓡 n) X) (x : X) :
    Form (TangentSpace (𝓡 n) x) :=
  LinearMap.mk₂ ℝ (fun v w => ricciTensor g x v w)
    (fun u v w => by simp) (fun a v w => by simp) (fun v u w => by simp) (fun v a w => by simp)

def pulledRicci (i : ℕ) (x : (space c).M) : Form (V c x) :=
  (ricForm ((B.term (index c i)).metric 0) (compare c i x)).compl₁₂ (dmap c i x) (dmap c i x)

/-- Ordinary convergence of the marked Ricci tensors on the diagonal. -/
theorem ricci_limit (x : (space c).M) (v w : V c x) :
    Tendsto (fun i => pulledRicci c i x v w) atTop (𝓝 (ricForm (metric c 0) x v w)) := by
  obtain ⟨C,φ,_,H,h⟩ := smooth_tail c 0
  have h0 : (0:ℝ) ∈ Set.Ioo (-radius 0) (radius 0) := ⟨neg_neg_of_pos (positive 0),positive 0⟩
  change Tendsto _ _ (𝓝 (ricciTensor (metric c 0) x v w))
  rw [← metricRicciAt_apply_eq_ricciTensor]
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_) (H.ricci_converges 0 h0 x v w)
  let f : (space c).M → M := H.spatial.maps.map i
  have hm : f = compare c i := (h i).2.2.2
  have ht : C.term (φ i) = B.term (index c i) := (h i).2.2.1
  change metricRicciAt ((C.term (φ i)).metric 0) (f x)
    (vec2 (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) = _
  rw [ht,hm,metricRicciAt_apply_eq_ricciTensor]
  rfl

end AtInfinity
end AncientKRF
