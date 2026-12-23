import FullKRF.FlowJetIntegral

/-! # The frequency comparison hypotheses for cutoff curvature energies -/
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


open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Metric.TensorInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
variable {j : ℕ}
variable (F : AncientFlow I M) (χ : C^∞⟮I, M; ℝ⟯)

open DifferentialGeometry.Analysis.Integration.Measure.Family
local notation "vol" g:arg => riemannianVolumeMeasure (I := I) (M := M) g


open DifferentialGeometry.Geometry.Metric.Family (nablaKRm04Field)

structure Bounds (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  scalar : ∀ t < (0:ℝ), ∀ x, |F.S.scalar t x| ≤ K
  base : ∀ t < (0:ℝ), ∀ x, Real.sqrt (nablaKRm04NormSqIntrinsic F.S 0 t x) ≤ K
  second : ∀ t < (0:ℝ), ∀ x, Real.sqrt (nablaKRm04NormSqIntrinsic F.S 2 t x) ≤ K

def cost (d : ℕ) (K B : ℝ) := 2 + 2*B + rateCost d K

theorem flow_estimates {K B r a : ℝ} (hK : Bounds F K) (hB : 0 ≤ B) (hr : 0 < r)
    (hχ : HasCompactSupport (χ : M → ℝ))
    (hc : ∀ t ∈ Ioo a 0, CutoffBound (F.S.metric t) χ B r (nablaKRm04Field F.S t 2)) :
    Estimates a 0 (cost (Module.finrank ℝ E) K B)
      (fun s => energy F χ 1 s + r) (energy F χ 2) := by
  have hk := rateCost_nonneg (Module.finrank ℝ E) hK.nonneg
  refine ⟨by unfold cost; positivity,
    ((energy_cont F χ hχ 1).mono Icc_subset_Iic_self).add continuousOn_const,
    (energy_cont F χ hχ 2).mono Icc_subset_Iic_self,?_,?_,?_⟩
  · intro t _
    exact add_pos_of_nonneg_of_pos (mass_nonneg (F.S.metric t) χ (nablaKRm04Field F.S t 1)) hr
  · intro t _
    exact mass_nonneg (F.S.metric t) χ (nablaKRm04Field F.S t 2)
  intro t ht
  refine ⟨_,_,(energy_deriv F χ hχ 1 ht.2).add_const r,energy_deriv F χ hχ 2 ht.2,?_⟩
  have hrates (x : M) := rates F.S F.onPast ⟨t,ht.2⟩ (Iic_mem_nhds ht.2) x
    (hK.base t ht.2 x) (hK.second t ht.2 x)
    (r := -F.S.scalar t x) (by rw [abs_neg]; exact hK.scalar t ht.2 x)
  have H := estimate (F.S.metric t) χ hχ (nablaKRm04Field F.S t 1) hk hB hr.le (hc t ht)
    (velocity_cont F 1 ht.2) (velocity_cont F 2 ht.2)
    (fun x => by simpa only [neg_mul,← sub_eq_add_neg] using! (hrates x).1)
    (fun x => by simpa only [neg_mul,← sub_eq_add_neg] using! (hrates x).2)
  exact H

end Frequency

end Paper
end AncientKRF
end
