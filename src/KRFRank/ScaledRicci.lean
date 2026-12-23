import KRFDrop.Ricci
import KRFRank.Shift
import KRFPropagation.Scaled

/-! # Two-sided transfer of Ricci lower bounds along backward dilations -/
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
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

open LinearLimit
variable (c : Seed B)

def pulledRicci (i : ℕ) (x : (space c).M) : Form (V c x) :=
  (AtInfinity.ricForm ((B.term (index c i)).metric 0) (compare c i x)).compl₁₂ (dmap c i x) (dmap c i x)

/-- Ordinary convergence of the marked Ricci tensors on the diagonal. -/
theorem ricci_limit (x : (space c).M) (v w : V c x) :
    Tendsto (fun i => pulledRicci c i x v w) atTop (𝓝 (AtInfinity.ricForm (metric c 0) x v w)) := by
  obtain ⟨C,φ,_,H,h⟩ := smooth_tail c 0
  have h0 : (0:ℝ) ∈ Set.Ioo (-radius 0) 1 := ⟨neg_neg_of_pos (positive 0),zero_lt_one⟩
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

/-- Strict Ricci positivity at a point is stable for the mapped points,
with a uniform constant. Both forms are compared on the fixed limit fiber. -/
theorem positive_near (x : (space c).M)
    (hp : ∀ v : V c x, v ≠ 0 → 0 < ricciTensor (metric c 0) x v v) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop,
      Slope.Lower ((B.term (index c i)).metric 0) (compare c i x) a := by
  obtain ⟨a,ha,hu⟩ := dominates (g := fun i => pulledForm c i 0 x)
    (G := form (metric c 0) x) (r := fun i => pulledRicci c i x)
    (R := AtInfinity.ricForm (metric c 0) x) (pull_converges c 0 zero_lt_one x) (ricci_limit c x) hp
  refine ⟨a,ha,?_⟩
  filter_upwards [hu,eventually_bijective c x] with i h hi v
  obtain ⟨w,rfl⟩ := hi.2 v
  exact h w

theorem lower_limit (x : (space c).M) {a : ℝ}
    (hl : ∀ᶠ i in atTop, Slope.Lower ((B.term (index c i)).metric 0) (compare c i x) a) :
    Slope.Lower (metric c 0) x a := by
  intro v
  exact le_of_tendsto_of_tendsto
    ((pull_converges c 0 zero_lt_one x v v).const_mul a)
    (ricci_limit c x v v) (hl.mono fun i hi => hi (dmap c i x v))

/-- Lower bound on the least Ricci eigenvalue, in units of the backward time scale. -/
def ScaledLower (F : AncientFlow (𝓡 n) M) (x : M) (T a : ℝ) : Prop :=
  ∀ v : TangentSpace (𝓡 n) x, a * (F.S.metric (-T)).inner x v v ≤
    T * ricciTensor (F.S.metric (-T)) x v v

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] in
theorem scaled_iff {x : M} {T a : ℝ} (ht : 0 < T) :
    ScaledLower F x T a ↔ Slope.Lower ((F.dilate ht).metric 0) x a := by
  rw [F.dilate_metric,zero_sub,mul_neg_one]
  unfold ScaledLower Slope.Lower
  apply forall_congr'
  intro v
  rw [scaleMetric_inner,ricciTensor_scaleMetric,mul_left_comm a T⁻¹, inv_mul_le_iff₀ ht]

end Backward
end AncientKRF
end
