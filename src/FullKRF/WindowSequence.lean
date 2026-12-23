import FullKRF.KahlerSequence
import FullKRF.Restriction

/-! # Finite Kähler flow windows on expanding neighborhoods -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open TopologicalSpace

/-- Growing finite time windows. Completeness is only needed on terminal
balls of fixed radius, eventually. No flow is extended to an ancient solution. -/
structure WindowSequence (n : ℕ) (κ : ℝ) where
  M : ℕ → Type u
  [top : ∀ i, TopologicalSpace (M i)]
  [charts : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [smooth : ∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [sep : ∀ i, T2Space (M i)]
  [sigma : ∀ i, SigmaCompactSpace (M i)]
  [conn : ∀ i, ConnectedSpace (M i)]
  [tb : ∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  J : ∀ i, TangentJ (𝓡 n) (M i)
  S : ∀ i, SolutionFamily (I := 𝓡 n) (M := M i)
  point : ∀ i, M i
  solves : ∀ i : ℕ, ∀ a : ℝ, -((i:ℝ)+2) ≤ a → ∀ ha : a < 0,
    IsSolutionOn (S i) (RealTimeInterval.closed a 0 ha.le)
  kahler : ∀ i : ℕ, ∀ s ∈ Icc (-(i:ℝ)) 0, IsKahler ((S i).metric s) (J i)
  bk : ∀ i : ℕ, ∀ s ∈ Icc (-(i:ℝ)) 0, ∀ x, BKAt ((S i).metric s) (J i) x
  bound : ℝ
  pos : 0 < bound
  upper : ∀ i : ℕ, ∀ s ∈ Icc (-(i:ℝ)) 0,
    ∀ y ∈ riemannianClosedBallOf ((S i).metric 0) (point i) i, (S i).scalar s y ≤ bound
  compact : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
    IsCompact (riemannianClosedBallOf ((S i).metric 0) (point i) R)
  positive : 0 < κ
  volumeAt : ∀ r a : ℝ, 0 < r → 0 < a → a^2 * bound ≤ 1 →
    ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf ((S i).metric 0) (point i) r,
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≤
        riemannianVolumeMeasure (𝓡 n) (M i) ((S i).metric 0)
          (riemannianBallOf ((S i).metric 0) x a)

attribute [instance] WindowSequence.top WindowSequence.charts WindowSequence.smooth
  WindowSequence.sep WindowSequence.sigma WindowSequence.conn WindowSequence.tb

namespace WindowSequence
variable (B : WindowSequence.{u} n κ)

theorem volume (r R : ℝ) (hr : 0 < r) (hrR : r < R) (C : ℝ) (hC : 0 ≤ C) :
    ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf ((B.S i).metric 0) (B.point i) r,
        ENNReal.ofReal (κ' * a ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≤
          riemannianVolumeMeasure (𝓡 n) (B.M i) ((B.S i).metric 0)
            (riemannianBallOf ((B.S i).metric 0) x a) := by
  let a := min (1/(B.bound+1)) (min (R-r) (1/(C+1)))
  have hb := B.pos
  have ha : 0 < a := by unfold a; positivity
  have har : r + a ≤ R := by
    have : a ≤ R-r := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hac : a ^ 4 * C ^ 2 ≤ 1 := by
    have hh : a ≤ 1/(C+1) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : a * C ≤ 1 := by nlinarith [(le_div_iff₀ (by positivity)).mp hh]
    have ha' : a ≤ 1 := (min_le_left _ _).trans (div_le_self zero_le_one (by linarith))
    have h2 : a^2 * C ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]
    have h3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg a) hC) h2 2
    nlinarith only [h3]
  refine ⟨a,κ,ha,B.positive,har,hac,B.volumeAt r a hr ha ?_⟩
  have hh := (le_div_iff₀ (by linarith : 0 < B.bound+1)).mp
    (show a ≤ 1/(B.bound+1) from min_le_left _ _)
  have h1 : a * B.bound ≤ 1 := by linarith
  have h2 : a ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]

theorem estimate (i : ℕ) (ht : t ∈ Icc (-(i:ℝ)) 0) (x : B.M i)
    (hx : x ∈ riemannianClosedBallOf ((B.S i).metric 0) (B.point i) i) :
    rmNorm ((B.S i).metric t) x ≤ 2 * (n:ℝ)^2 * B.bound := by
  have hm := (pointwise_pinching (B.kahler i t ht) x (B.bk i t ht x)).2
  rw [finrank_euclideanSpace_fin] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (B.upper i t ht x hx) (by positivity))

theorem restrict_slab [NeZero n] (i k : ℕ) (hi : k ≤ i) :
    IsSolutionOn ({ metric := fun t => ((B.S i).metric t).restrictOpen (⊤ : Opens (B.M i)) } :
      SolutionFamily (I := 𝓡 n) (M := (⊤ : Opens (B.M i))))
      (RealTimeInterval.closed (-((k+2:ℕ):ℝ)) 0 (by exact neg_nonpos.mpr (by positivity))) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 (B.M i) := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold (𝓡 n) 2 (B.M i) := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen
    (B.S i) (B.solves i (-((k+2:ℕ):ℝ)) (by push_cast; gcongr) (neg_neg_of_pos (by positivity))) _

end WindowSequence

end Paper
end AncientKRF
end
