import FullKRF.FactorMatching

/-! # From overlapping marked charts to a family of periods on the scalar superlevel set -/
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
variable {m : ℕ} {a e ε : ℝ} {x z : M}


variable {c : ℝ}
omit [SigmaCompactSpace M]

/-- The hypothesis about model neighborhoods at and above level c.
Each comparison has its own positive error at most ε. -/
def HighModels (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (m : ℕ) (κ c ε : ℝ) : Prop :=
  ∀ x, c ≤ metricScalarAt G x → Nonempty (ModelChart G J x m κ ε)

/-- The geometric input needed from the model decomposition and Lemmas
3.9–3.11. Equalities of dimension, volume and all estimates are derived. -/
def MarkedChart.Compatible (P : MarkedChart G J x m κ ε)
    (Q : MarkedChart G J z m κ ε) (a : ℝ) : Prop :=
  ∃ f : {i // a ≤ P.P.s i} → Fin Q.P.count, Function.Injective f ∧
    ∀ i, a/2 ≤ Q.P.s (f i) ∧ P.SameMetric Q i.val (f i) ∧ P.SamePeriod Q i.val (f i)

theorem MarkedChart.Compatible.matching {P : MarkedChart G J x m κ ε}
    {Q : MarkedChart G J z m κ ε} (h : P.Compatible Q a) : P.data.Match Q.data a := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,fun i => ⟨same_of_metric_period (h i).2.1 (h i).2.2,(h i).1⟩⟩

def OverlapAtlas (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (m : ℕ) (κ c ε a : ℝ) : Prop :=
  ∃ P : ∀ x : {x // c ≤ metricScalarAt G x}, MarkedChart G J x.val m κ ε,
    ∀ x y, ((P x).W ∩ (P y).W).Nonempty → (P x).Compatible (P y) a

theorem OverlapAtlas.periods (h : OverlapAtlas G J m κ c ε a)
    (hn : n = 2*m) (k : IsKahler G J) (ha : 0 < a) (hs : ε ≤ leafThreshold m (a/2)) :
    MatchedPeriods (metricScalarAt G) c m a (chartCost m * ε) := by
  obtain ⟨P,h⟩ := h
  refine ⟨fun x => (P x).data,fun x => (P x).estimates hn k ha hs,?_⟩
  intro x
  have ht : ∀ᶠ y : {z // c ≤ metricScalarAt G z} in 𝓝 x, y.val ∈ (P x).W :=
    continuous_subtype_val.continuousAt (P x).W_mem
  filter_upwards [ht] with y hy
  have hy' := (P y).W_center
  exact ⟨(h x y ⟨y.val,hy,hy'⟩).matching,(h y x ⟨y.val,hy',hy⟩).matching⟩

end Paper
end AncientKRF
end
