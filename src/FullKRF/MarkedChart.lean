import FullKRF.MarkedFactors
import FullKRF.ModelChart

/-! # The periods of whole model leaves satisfy the path estimates -/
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


open FormPower

structure MarkedChart (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (x : M) (m : ℕ) (κ ε : ℝ) where
  D : ModelChart G J x m κ ε
  P : MarkedFactors D.H D.K m

namespace MarkedChart
omit [SigmaCompactSpace M]
variable (A : MarkedChart G J x m κ ε)

def W : Set M :=
  A.D.C.region ((A.P.B A.P.top).tube A.D.y (A.D.η⁻¹/10))

theorem W_mem : A.W ∈ 𝓝 x := by
  have h := A.D.C.positive
  exact A.D.region_nhds _ (by positivity)

theorem W_center : x ∈ A.W := mem_of_mem_nhds A.W_mem

def center : A.D.C.U := ⟨x,A.D.C.source_point⟩

/- The value outside the domain of a whole leaf will never be used.
For each factor under consideration we prove the whole-leaf condition. -/
open scoped Classical in
def atPoint (i : Fin A.P.count) (p : A.D.C.U) : ℝ :=
  if h : ∀ z, (A.P.B i).leaf (A.D.C.φ p).val z ∈ A.D.C.V then
    period (A.P.kahler i) (A.P.dim i) G J (A.D.C.sheet (A.P.B i) (A.D.C.φ p).val h)
  else 0

theorem atPoint_eq (i : Fin A.P.count) (p : A.D.C.U) {U : Set A.D.Y}
    (hu : U ⊆ A.D.C.V) (hp : ∀ z, (A.P.B i).leaf (A.D.C.φ p).val z ∈ U) :
    A.atPoint i p = period (A.P.kahler i) (A.P.dim i) G J
      (Subtype.val ∘ A.D.C.leafMap (A.P.B i) hu p hp) := by
  unfold atPoint
  rw [dite_eq_left (show ∀ z, (A.P.B i).leaf (A.D.C.φ p).val z ∈ A.D.C.V from
    fun z => hu (hp z)),A.D.C.sheet_leafMap (A.P.B i) hu p hp]

def data : FactorPeriods m := A.P.data (fun i => A.atPoint i A.center)

theorem estimates (hn : n = 2*m) (k : IsKahler G J)
    (ha : 0 < a) (hs : ε ≤ leafThreshold m (a/2)) :
    A.data.Estimates (metricScalarAt G x) a (chartCost m * ε) := by
  intro i hi
  have he := A.D.C.positive
  have hx := A.D.region_mem (A.P.B A.P.top) (show 0 < A.D.η⁻¹/4 by positivity)
  obtain ⟨hu,hx',ht,hb⟩ := lemma_3_8 hn k A.D.kahler A.D.positive A.D.C A.D.error
    (half_pos ha) (A.D.le.trans hs) (A.P.einstein A.P.top) A.P.max_lower
    (A.P.einstein i) hi (A.P.kahler i) (A.P.holomorphic i) (A.P.dim i) hx
  change PeriodBand _ (_ * A.P.s i) (A.P.V i) (A.atPoint i A.center) (A.P.L i)
  rw [A.atPoint_eq i A.center hu ht]
  exact (band_of_integral (A.P.pos i) hb).weaken
    (mul_le_mul_of_nonneg_left A.D.le (chartCost_nonneg m)) (A.P.V_pos i).le

end MarkedChart

end Paper
end AncientKRF
end
