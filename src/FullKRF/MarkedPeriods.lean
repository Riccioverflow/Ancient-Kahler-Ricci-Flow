import FullKRF.LeafPeriods
import FullKRF.FactorMatching

/-! # Constancy of the marked periods from the one-chart lemma -/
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
variable {m : ℕ} {a ε : ℝ} {x y z : M}
open FormPower
namespace MarkedChart
omit [SigmaCompactSpace M]


variable (P : MarkedChart G J x m κ ε)

def V : Set M :=
  P.D.C.region ((P.P.B P.P.top).tube P.D.y (P.D.η⁻¹/4))

theorem W_subset_V : P.W ⊆ P.V := by
  have he := P.D.C.positive
  apply P.D.C.region_mono
  intro u hu
  exact lt_of_lt_of_le hu (ENNReal.ofReal_le_ofReal
    (show P.D.η⁻¹/10 ≤ P.D.η⁻¹/4 by linarith [inv_pos.mpr he]))

theorem atPoint_const (k : IsKahler G J) (ha : 0 < a) (hs : ε ≤ tubeThreshold m a)
    (i : Fin P.P.count) (hi : a ≤ P.P.s i)
    (p q : P.D.C.U) (hp : p.val ∈ P.V) (hq : q.val ∈ P.V) :
    P.atPoint i p = P.atPoint i q := by
  obtain ⟨hu,_,_,h₁,h₂,_,_,he⟩ := lemma_3_9 k P.D.C ha (P.D.le.trans hs)
    (P.P.einstein P.P.top) P.P.max_lower (P.P.einstein i) hi
    (P.P.kahler i) (P.P.dim i) hp hq
  rw [P.atPoint_eq i p hu h₁,P.atPoint_eq i q hu h₂]
  exact he

theorem atPoint_center (k : IsKahler G J) (ha : 0 < a) (hs : ε ≤ tubeThreshold m a)
    (i : Fin P.P.count) (hi : a ≤ P.P.s i) (p : P.D.C.U) (hp : p.val ∈ P.W) :
    P.atPoint i p = P.atPoint i P.center :=
  P.atPoint_const k ha hs i hi p P.center (P.W_subset_V hp) (P.W_subset_V P.W_center)

end MarkedChart

end Paper
end AncientKRF
end
