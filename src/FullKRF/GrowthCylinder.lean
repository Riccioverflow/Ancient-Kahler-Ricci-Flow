import FullKRF.WindowGrowth

/-! # A finite obstruction depending only on the dimension and the volume ratio -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}

/-- The larger time interval supplies interior regularity. All spatial
estimates are on just one fixed terminal ball. -/
structure GrowthCylinder (n : ℕ) (κ : ℝ) (i : ℕ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [smooth : IsManifold (𝓡 n) ∞ X]
  [sep : T2Space X]
  [sigma : SigmaCompactSpace X]
  [conn : ConnectedSpace X]
  S : SolutionFamily (I := 𝓡 n) (M := X)
  J : TangentJ (𝓡 n) X
  p : X
  solves : ∀ a : ℝ, -((i:ℝ)+2) ≤ a → ∀ ha : a < 0,
    IsSolutionOn S (RealTimeInterval.closed a 0 ha.le)
  kahler : ∀ s ∈ Icc (-(i:ℝ)) 0, IsKahler (S.metric s) J
  bk : ∀ s ∈ Icc (-(i:ℝ)) 0, ∀ x, BKAt (S.metric s) J x
  compact : IsCompact (riemannianClosedBallOf (S.metric 0) p i)
  unit : S.scalar 0 p = 1
  upper : ∀ s ∈ Icc (-(i:ℝ)) 0,
    ∀ y ∈ riemannianClosedBallOf (S.metric 0) p i, S.scalar s y ≤ 8
  growth : ∀ s ∈ Icc (-(i:ℝ)) 0,
    ∀ y ∈ riemannianClosedBallOf (S.metric 0) p i,
    ∀ r : ℝ, 0 < r → r ≤ (i:ℝ) →
      ENNReal.ofReal (κ * r^n) ≤ Factor.vol (S.metric s) y r

attribute [instance] GrowthCylinder.top GrowthCylinder.charts GrowthCylinder.smooth
  GrowthCylinder.sep GrowthCylinder.sigma GrowthCylinder.conn

namespace GrowthCylinder

def sequence (hκ : 0 < κ) (P : ∀ i, GrowthCylinder.{u} n κ i) : WindowSequence.{u} n κ where
  M i := (P i).X
  tb i := by
    let : IsManifold (𝓡 n) 1 (P i).X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
    infer_instance
  J i := (P i).J
  S i := (P i).S
  point i := (P i).p
  solves i := (P i).solves
  kahler i := (P i).kahler
  bk i := (P i).bk
  bound := 8
  pos := by norm_num
  upper i := (P i).upper
  compact R _ := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with i hi
    exact (P i).compact.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (riemannianClosedBallOf_mono _ _ hi)
  positive := hκ
  volumeAt r a _ ha _ := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)] with i hr hi
    intro x hx
    rw [finrank_euclideanSpace_fin]
    exact (P i).growth 0 ⟨by simp,le_rfl⟩ x (riemannianClosedBallOf_mono _ _ hr hx) a ha hi

theorem obstruction [NeZero n] (hd : n = 2*m) (hκ : 0 < κ) :
    ∃ i : ℕ, IsEmpty (GrowthCylinder.{u} n κ i) := by
  by_contra hn
  have hx (i : ℕ) : Nonempty (GrowthCylinder.{u} n κ i) :=
    not_isEmpty_iff.mp (fun h => hn ⟨i,h⟩)
  let P := fun i => Classical.choice (hx i)
  exact WindowSequence.no_growth (B := sequence hκ P) hd
    (fun i => (P i).growth) (fun i => (P i).unit)

end GrowthCylinder

end Paper
end AncientKRF
end
