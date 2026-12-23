import FullKRF.MarkedChart
import DifferentialGeometry.Geometry.Metric.Pullback.CrossVolumeNaturality

/-! # The numerical invariants of corresponding factors of the same normalized type -/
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


namespace MarkedChart
omit [SigmaCompactSpace M]
variable (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J z m κ ε)

def normalized (i : Fin P.P.count) :=
  scaleMetric (P.P.s i) (P.P.pos i) (P.P.B i).g

def SameMetric (i : Fin P.P.count) (j : Fin Q.P.count) : Prop :=
  ∃ f : (P.P.B i).X ≃ₘ⟮𝓡 (P.P.B i).d,𝓡 (Q.P.B j).d⟯ (Q.P.B j).X,
    pullbackMetricCross (Q.normalized j) f = P.normalized i

variable {P Q} {i : Fin P.P.count} {j : Fin Q.P.count}

theorem SameMetric.dim (h : P.SameMetric Q i j) : P.P.L i = Q.P.L j := by
  obtain ⟨f,_⟩ := h
  obtain ⟨v⟩ := (inferInstance : Nonempty (P.P.B i).X)
  have he := (f.mfderivToContinuousLinearEquiv (by simp) v).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin (P.P.B i).d)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (Q.P.B j).d)) at he
  rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,← P.P.dim,← Q.P.dim] at he
  omega

theorem SameMetric.volume (h : P.SameMetric Q i j) : P.P.V i = Q.P.V j := by
  obtain ⟨f,hf⟩ := h
  let : MeasurableSpace (P.P.B i).X := borel _
  let : MeasurableSpace (Q.P.B j).X := borel _
  have hm := Metric.Pullback.volumeMeasurePreserving_pullbackMetricCross (Q.normalized j) f
  rw [hf] at hm
  change FormPower.vol (P.normalized i) = FormPower.vol (Q.normalized j)
  unfold FormPower.vol MeasureTheory.Measure.real
  exact congrArg ENNReal.toReal (hm.measure_preimage MeasurableSet.univ.nullMeasurableSet)

/-- The portion of Lemma 3.11 needed for the continuation argument:
the periods of the leaves through the two centers agree. -/
def SamePeriod (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J z m κ ε)
    (i : Fin P.P.count) (j : Fin Q.P.count) : Prop :=
  P.atPoint i P.center = Q.atPoint j Q.center

theorem same_of_metric_period (h : P.SameMetric Q i j) (hp : P.SamePeriod Q i j) :
    P.data.Same Q.data i j := ⟨h.dim,h.volume,hp⟩

end MarkedChart

end Paper
end AncientKRF
end
