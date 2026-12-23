import FullKRF.LimitAssignment
import FullKRF.PositivePull

/-! # Transport pointed identifications back to the actual marked chart factors -/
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

namespace MarkedFactors
variable {m : ℕ} {D : MarkedFactors G J m}

theorem unit_chart (hd : ProductMarking J m κ D) (h : D.HasFlows b) (p : M) (i : Fin D.count) :
    (pointed hd h p i).unitMetric = scaleMetric (D.s i) (D.pos i) (D.B i).g := by
  unfold PointedFactor.unitMetric
  simp only [pointed_scalar,pointed_metric]

end MarkedFactors

namespace MarkedChart
omit [SigmaCompactSpace M]
variable {m : ℕ} {ε r : ℝ} {x y : M} {P : MarkedChart G J x m κ ε}
    {Q : MarkedChart G J y m κ ε}
    {i : Fin P.P.count} {j : Fin Q.P.count}

theorem match_factorAt {d l : ℕ} (hP : ProductMarking P.D.K m κ P.P)
    (hQ : ProductMarking Q.D.K m κ Q.P) (hp : P.P.HasFlows b) (hq : Q.P.HasFlows t)
    (p : P.D.Y) (q : Q.D.Y) (hi : (P.P.B i).d = d) (hj : (Q.P.B j).d = l)
    (U : (MarkedFactors.factorAt hP hp p i hi).Identification
         (MarkedFactors.factorAt hQ hq q j hj))
    (hr : |Q.P.s j / P.P.s i - 1| < r) :
    P.HolomorphicMatch Q i j r := by
  subst d
  subst l
  change (MarkedFactors.pointed hP hp p i).Identification (MarkedFactors.pointed hQ hq q j) at U
  obtain ⟨f,_,_,he,hc⟩ := U.global
  rw [MarkedFactors.unit_chart,MarkedFactors.unit_chart] at he
  exact ⟨hr,f,he,hc⟩

theorem HolomorphicMatch.oriented (h : P.HolomorphicMatch Q i j r) :
    ∃ f : (P.P.B i).X ≃ₘ⟮𝓡 (P.P.B i).d,𝓡 (Q.P.B j).d⟯ (Q.P.B j).X,
      pullbackMetricCross (Q.normalized j) f = P.normalized i ∧
      FormPower.Oriented (P.P.kahler i) (P.P.dim i) (Q.P.B j).g (Q.P.K j) f := by
  obtain ⟨_,f,he,hc⟩ := h
  exact ⟨f,he,FormPower.oriented_homothety _ _ (Q.P.pos j) (P.P.pos i) he hc⟩

end MarkedChart

end Paper
end AncientKRF
end
