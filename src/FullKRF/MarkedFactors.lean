import FullKRF.LeafEstimate
import FullKRF.MatchedPeriods

/-! # The marked model factors and their normalized volumes -/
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


open MeasureTheory
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem FormPower.vol_pos [CompactSpace M] [Nonempty M]
    (G : SmoothRiemannianMetric (𝓡 n) M) : 0 < vol G := by
  let μ := riemannianVolumeMeasure (𝓡 n) M G
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure G
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace G
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top μ univ)

/-- Only the properties of the marked factors used for the path estimate.
The existence of these markings is a separate assertion. -/
structure MarkedFactors (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (m : ℕ) where
  count : ℕ
  card : count ≤ m
  s : Fin count → ℝ
  pos : ∀ i, 0 < s i
  sum : ∑ i, s i = 1
  top : Fin count
  maximal : ∀ i, s i ≤ s top
  B : Fin count → LeafProduct G
  einstein : ∀ i, (B i).Einstein m (s i)
  L : Fin count → ℕ
  dim : ∀ i, 2*L i = (B i).d
  K : ∀ i, TangentJ (𝓡 (B i).d) (B i).X
  kahler : ∀ i, IsKahler (B i).g (K i)
  holomorphic : ∀ i, (B i).Holomorphic (K i) J

namespace MarkedFactors
omit [SigmaCompactSpace M] [T2Space M]
variable (D : MarkedFactors G J m)

theorem max_lower : 1/(m:ℝ) ≤ D.s D.top :=
  (max_factor_scalar D.s D.top (by simpa using D.card) (fun i => (D.pos i).le) D.sum D.maximal).1

theorem dim_pos (i : Fin D.count) : 0 < D.L i := by
  have h := (D.einstein i).lower
  rw [← D.dim] at h
  omega

def V (i : Fin D.count) := (D.B i).modelVolume (D.s i) (D.pos i)

theorem V_pos (i : Fin D.count) : 0 < D.V i :=
  vol_pos (scaleMetric (D.s i) (D.pos i) (D.B i).g)

def data (I : Fin D.count → ℝ) : FactorPeriods m where
  count := D.count
  card := D.card
  s := D.s
  pos := D.pos
  sum := D.sum
  dim := D.L
  dim_pos := D.dim_pos
  vol := D.V
  vol_pos := D.V_pos
  period := I

end MarkedFactors

end Paper
end AncientKRF
end
