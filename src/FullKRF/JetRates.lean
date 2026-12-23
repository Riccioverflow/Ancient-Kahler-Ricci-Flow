import FullKRF.JetReactions

/-! # Comparison of the evolution of the first two curvature energies with a tensor heat equation -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (towerReactionSum)
namespace AncientKRF
namespace Paper
namespace Frequency

set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}


open DifferentialGeometry.Geometry.Metric.Family (nablaKRm04Field)
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field (Tensor0SField)

abbrev CovField (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] (j : ℕ) := Tensor0SField (𝕜 := ℝ) (I := I) (M := X) (n := ∞) j

variable {j : ℕ}

def massRate (g : SmoothRiemannianMetric I M) (T : CovField I M j) (x : M) : ℝ :=
  2 * inner0S g x j (roughLap0SField g T x) (T x)

def energyRate (g : SmoothRiemannianMetric I M) (T : CovField I M j) (x : M) : ℝ :=
  2 * inner0S g x (j+1) (metricNabla0S g (roughLap0SField g T) x) (metricNabla0S g T x)

def rateCost (d : ℕ) (K : ℝ) :=
  2 * |rmTowerCost d 1| * K + 2 * |rmTowerCost d 2| * K + 2 * |commCost d 1| * K + K

theorem rateCost_nonneg (d : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ rateCost d K := by
  unfold rateCost
  positivity

theorem rates (S : SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (t : D.RegularTime) (ht : D.carrier ∈ 𝓝 (t : ℝ)) (x : M)
    {K r : ℝ} (h₀ : Real.sqrt (nablaKRm04NormSqIntrinsic S 0 t x) ≤ K)
    (hk : Real.sqrt (nablaKRm04NormSqIntrinsic S 2 t x) ≤ K) (hr : |r| ≤ K) :
    let w := nablaKRm04NormSqIntrinsic S
    let C := rateCost (Module.finrank ℝ E) K
    let T := nablaKRm04Field S t 1
    massRate (S.metric t) T x - C*w 1 t x ≤
        deriv (fun s => w 1 s x) (t : ℝ) + r*w 1 t x ∧
      deriv (fun s => w 2 s x) (t : ℝ) + r*w 2 t x ≤
        energyRate (S.metric t) T x + C*(w 1 t x + w 2 t x) := by
  let w := nablaKRm04NormSqIntrinsic S
  have hu := nablaKRm04NormSqIntrinsic_nonneg S 1 t x
  have hv := nablaKRm04NormSqIntrinsic_nonneg S 2 t x
  obtain ⟨u,du,bu⟩ := jet_derivative S hS 1 t x
  obtain ⟨v,dv,bv⟩ := jet_derivative S hS 2 t x
  have hx := (commutator S hS 1 t x).trans (second_reaction w _ t x hu hv h₀ hk)
  have h₁ := bu.trans (first_reaction w _ t x hu h₀)
  have h₂ := bv.trans (second_reaction w _ t x hu hv h₀ hk)
  have hK := (abs_nonneg r).trans hr
  let d := Module.finrank ℝ E
  have hb : 2 * |rmTowerCost d 1| * K + K ≤ rateCost d K := by
    unfold rateCost
    linarith [show 0 ≤ 2 * |rmTowerCost d 2| * K by positivity,
      show 0 ≤ 2 * |commCost d 1| * K by positivity]
  have hc : 2 * |rmTowerCost d 2| * K + 2 * |commCost d 1| * K + K ≤ rateCost d K := by
    unfold rateCost
    linarith [show 0 ≤ 2 * |rmTowerCost d 1| * K by positivity]
  dsimp only
  rw [(du.hasDerivAt ht).deriv,(dv.hasDerivAt ht).deriv]
  constructor
  · unfold massRate
    linarith only [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right (abs_le.mp hr).1 hu,
      mul_le_mul_of_nonneg_right hb hu]
  have he := (abs_le.mp hx).2
  change 2 * inner0S (S.metric t) x 6
    (roughLap0SField (S.metric t) (nablaKRm04Field S t 2) x -
      metricNabla0S (S.metric t) (roughLap0SField (S.metric t) (nablaKRm04Field S t 1)) x)
    (nablaKRm04Field S t 2 x) ≤ _ at he
  have hsub : ∀ U V W : TensorField.Tensor0SSpace 6 I x,
      inner0S (S.metric t) x 6 (U-V) W =
        inner0S (S.metric t) x 6 U W - inner0S (S.metric t) x 6 V W := by
    intro U V W
    simp only [inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_sub, LinearMap.sub_apply]
  rw [hsub] at he
  unfold energyRate
  rw [show metricNabla0S (S.metric t) (nablaKRm04Field S t 1) = nablaKRm04Field S t 2 from rfl]
  linarith only [(abs_le.mp h₂).2,he,mul_le_mul_of_nonneg_right (abs_le.mp hr).2 hv,
    mul_le_mul_of_nonneg_right hc (add_nonneg hu hv),mul_nonneg hK hu]

end Frequency

end Paper
end AncientKRF
end
