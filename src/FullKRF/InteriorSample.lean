import FullKRF.SelectFinite
import FullKRF.FiniteSample
import FullKRF.Blowups

/-! # Selecting a controlled finite-time rescaling by the terminal metric -/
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
namespace FiniteKahler

def cutoff (n i : ℕ) (ρ : ℝ) : ℝ :=
  (ρ + 2*(depth n+((i:ℝ)+2)))^2 / ρ^2

variable [ConnectedSpace M] [NeZero n] {ρ : ℝ}

theorem sample (h : FiniteKahler S J κ) (hρ : 0 < ρ) (ht : ρ ≤ t)
    (ht' : t + ρ ≤ 2) (x : M) (hx : cutoff n i ρ < S.scalar t x) :
    ∃ P : FiniteSample.{u} n κ 4 i, P.rescaled.scalar (-depth n) P.p = 1 := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : MetricSpace M := inducedMetricSpace (S.metric 2)
  let : ProperSpace M := inducedMetricSpace_properSpace_of_riemannianMetricComplete
    (h.complete 2 ⟨by norm_num,le_rfl⟩)
  obtain ⟨r,z,Q,hQ,hr,hl,h1,hw⟩ := select_finite (R := fun z : ℝ × M => S.scalar z.1 z.2)
    hρ (depth_pos n) (L := (i:ℝ)+2) (by positivity) h.solves.scalarCont t ht ht' x hx
  have hp := zero_lt_one.trans hQ
  refine ⟨{ X := M, S := S, J := J, data := h, p := z, t := r, Q := Q,
            pos := hp, right := hr.2, left := hl, upper := ?_ }, ?_⟩
  swap
  · change (parabolicSolution S r Q hp).scalar (-depth n) z = 1
    rw [parabolicSolution_scalar]
    change Q⁻¹ * S.scalar (r + -depth n/Q) z = 1
    rw [show S.scalar (r + -depth n/Q) z = Q from h1,
      inv_mul_cancel₀ hp.ne']
  intro s hs y hy
  rw [parabolicSolution_scalar]
  change Q⁻¹ * S.scalar (r + s/Q) y ≤ 4
  rw [← div_eq_inv_mul,div_le_iff₀ hp]
  exact hw s ⟨by linarith [hs.1],hs.2⟩ y
    ((h.terminal_distance hr hp z y (Nat.cast_nonneg i) hy).trans (by linarith))

end FiniteKahler

end Paper
end AncientKRF
end
