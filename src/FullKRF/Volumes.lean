import FullKRF.Blowups
import KRFExperiment.Volume

/-! # Local volume and compactness on the rescaled terminal slices -/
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

namespace Blowups
variable (B : Blowups J κ)

theorem volume (r R : ℝ) (hr : 0 < r) (hrR : r < R) (C : ℝ) (hC : 0 ≤ C) :
    ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) r,
        ENNReal.ofReal (κ' * a ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≤
          riemannianVolumeMeasure (𝓡 n) M ((B.flow i).S.metric 0)
            (riemannianBallOf ((B.flow i).S.metric 0) x a) := by
  let a := min (1/2:ℝ) (min (R-r) (1/(C+1)))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/2 := min_le_left _ _
  have har : r + a ≤ R := by
    have : a ≤ R-r := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hac : a ^ 4 * C ^ 2 ≤ 1 := by
    have hh : a ≤ 1/(C+1) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : a * C ≤ 1 := by nlinarith [(le_div_iff₀ (by positivity)).mp hh]
    have h2 : a^2 * C ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]
    have h3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg a) hC) h2 2
    nlinarith only [h3]
  have hκ := ((B.data 0).nc 0 le_rfl).1
  refine ⟨a,κ,ha,hκ,har,hac,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with i hi
  intro x hx
  apply ((B.data i).nc 0 le_rfl).volume x ha
  intro y hy
  have hy' : y ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) i := by
    refine (riemannianEDistOf_triangle _ _ x _).trans ((add_le_add hx
      (le_of_lt (show riemannianEDistOf ((B.flow i).S.metric 0) x y < ENNReal.ofReal a from hy))).trans ?_)
    rw [← ENNReal.ofReal_add hr.le ha.le]
    exact ENNReal.ofReal_le_ofReal (har.trans hi)
  exact (B.upper i 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg i),le_rfl⟩ y hy').trans
    ((le_div_iff₀ (sq_pos_of_pos ha)).mpr (by nlinarith))

theorem compact [NeZero n] [ConnectedSpace M] (i : ℕ) (R : ℝ) :
    IsCompact (riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) R) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  exact ((B.flow i).complete 0 le_rfl).closedEBall_isCompact _ _

end Blowups

end Paper
end AncientKRF
end
