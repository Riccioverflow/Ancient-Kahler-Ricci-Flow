import FullKRF.ObcError
import FullKRF.ObcSquare

/-! # Strict reaction inequality at a penalized contact pair -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField

def cost (n : ℕ) (L : ℝ) := (n:ℝ)^2 * (12*(4*L+6)) + 1

theorem cost_pos (n : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 < cost n L := by
  unfold cost
  positivity

variable [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]
local notation "Rk" => Module.finrank ℝ E

/-- The coefficient on the right depends only on the dimension and
a bound for the curvature on the compact region used in the argument.
The Hermitian inner product penalty may be arbitrarily large. -/
theorem reaction (hk : IsKahler g J)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hr : rmNorm g x ≤ L)
    (h : ∀ a b : Vx, 0 ≤ test g J α δ a b) (hz : test g J α δ u v = 0) :
    α^2 / 2 * overlap g J u v <
      2 * curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (j u) v (j v)) +
        cost Rk L * δ * mass g J u v := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  have ha := anti_lower hk he hu hv hδ.le h hz
  have hb := positive_square hk he hu h hz
  have hh : 0 ≤ overlap g J u v := by unfold overlap; positivity
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hα (by linarith : α ≤ α+2*δ) 2) hh
  have h₂ := mul_le_mul_of_nonneg_left
    (show 4*rmNorm g x+6*δ ≤ 4*L+6 by linarith) (show 0 ≤ (Rk:ℝ)^2*12*δ by positivity)
  have h₃ : 1 ≤ mass g J u v := by rw [mass,hu,hv,one_mul]; linarith
  have h₄ := le_mul_of_one_le_right (mul_pos (cost_pos Rk hL) hδ).le h₃
  rw [bisection_reaction hk he]
  unfold cost at h₄ ⊢
  unfold antiTrace at ha
  linarith only [ha,hb,h₁,h₂,h₄,hδ]

end AncientKRF.Paper.Orthogonal
end
