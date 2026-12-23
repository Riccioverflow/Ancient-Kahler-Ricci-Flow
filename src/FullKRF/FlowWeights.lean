import FullKRF.WeightedError
import FullKRF.SlabEquivalence

/-! # An integrable weight with uniform logarithmic gradient on the time slab -/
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
variable {F : AncientFlow I M} {a : ℝ}

open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local notation "vol" g:arg => riemannianVolumeMeasure (I := I) (M := M) g



/-- A single weight and a family of compact cutoffs for the entire time interval. -/
structure Weights (F : AncientFlow I M) (a : ℝ) where
  η : C^∞⟮I,M;ℝ⟯
  pos : ∀ x, 0 < η x
  A : ℝ
  hA : 0 ≤ A
  grad : ∀ t ∈ Ioo a 0, ∀ x, slope (F.S.metric t) η x ≤ A * η x ^ 2
  initial : Integrable (fun x => η x ^ 2) (vol (F.S.metric a))
  μ : Measure M
  dominates : ∀ t ∈ Ioo a 0, vol (F.S.metric t) ≤ μ
  bound : Integrable (fun x => η x ^ 2) μ
  sets : CompactExhaustion M
  χ : ℕ → C^∞⟮I,M;ℝ⟯
  supp : ∀ n, HasCompactSupport (χ n : M → ℝ)
  size : ∀ n x, |χ n x| ≤ 1
  one : ∀ n, ∀ x ∈ sets n, χ n x = 1
  L : ℝ
  hL : 0 ≤ L
  lip : ∀ n, ∀ t ∈ Ioo a 0, ∀ x, slope (F.S.metric t) (χ n) x ≤ L

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem weights [ConnectedSpace M] (p : M) (ha : a < 0)
    (hn : RealPropagation.Nonneg F) {K : ℝ} (h : Bounds F K) : Nonempty (Weights F a) := by
  obtain ⟨Λ,hΛ,he⟩ := slab_equivalence F hn h ha
  let g := F.S.metric a
  have hr : DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0:ℝ)^2)) := by
    intro x v
    norm_num
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact hn a ha.le x v
  let c : ℝ := (Module.finrank ℝ E : ℝ) + 1
  have hc : 0 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < 2 * c := by
    unfold c
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨η,hη,_,hgrad,hi⟩ :=
    exists_positive_smooth_exp_distance_weight_integrable_sq g (F.complete a ha.le)
      p le_rfl hr hc
  let X := manifoldCompactExhaustion (I := I) (M := M)
  obtain ⟨L,hL,χ,hs,hc',ho,hl⟩ :=
    DifferentialGeometry.Analysis.Calculus.Cutoff.exists_contMDiff_compactExhaustion_cutoff_of_uniformEquivalent
      g (F.complete a ha.le) p X F.S.metric (Ioo a 0) hΛ he
  let μ : Measure M := ENNReal.ofReal (Real.sqrt (Λ^Module.finrank ℝ E)) • vol g
  have hΛ' := zero_lt_one.trans_le hΛ
  refine ⟨⟨η,hη,Λ*(9*c^2),by positivity,?_,hi,μ,?_,hi.smul_measure ENNReal.ofReal_ne_top,
    X,χ,hs,hc',ho,L,hL,hl⟩⟩
  · intro t ht x
    have hb := normSq0S_upper_le_of_equiv g (F.S.metric t) x 1 hΛ (he t ht x)
      (differential1FormFun η x)
    rw [pow_one] at hb
    exact (hb.trans (mul_le_mul_of_nonneg_left (hgrad x) hΛ'.le)).trans_eq (mul_assoc _ _ _).symm
  intro t ht
  exact volumeMeasure_le g (F.S.metric t) hΛ' (fun x v => (he t ht x v).2)

end Frequency

end Paper
end AncientKRF
end
