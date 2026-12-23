import FullKRF.ObcRow

/-! # The positive square in the curvature reaction pays for the inner product penalty -/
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


local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
variable {z : TangentSpace I x}

omit [FiniteDimensional ℝ E] in
theorem row_square (he : ∀ i k, g.inner x (e i) (e k) = if i = k then 1 else 0)
    (l : Vx →ₗ[ℝ] ℝ) (hz : g.inner x z z = 1) :
    l z ^ 2 ≤ ∑ i, l (e i)^2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => g.inner x (e i) z)
    (fun i => l (e i))
  have h := congrArg l (orth_coordinates e he z)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rwa [h,parseval_frame he,hz,one_mul] at hcs

variable [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]
local notation "R" => paperRm g x

theorem line_square (hk : IsKahler g J)
    (he : ∀ i k, g.inner x (e i) (e k) = if i = k then 1 else 0)
    (hu : g.inner x u u = 1) (hz : g.inner x z z = 1) (v : Vx) :
    linePart R (j) u v u z ^ 2 ≤ ∑ i, ∑ k,
      linePart R (j) u v (e i) (e k) ^ 2 := by
  have h := hk.identities x
  have a := paperRm_smul g x
  have hswap (b : Vx) : linePart R (j) u v b z = linePart R (j) v u z b := by
    rw [linePart,linePart,h.pair u b,h.pair u (j b)]
  refine le_trans (b := ∑ i, linePart R (j) u v (e i) z ^ 2) ?_ ?_
  · simp only [hswap]
    exact row_square he (h.lineRow a v u z) hu
  exact Finset.sum_le_sum fun i _ => row_square he (h.lineRow a u v (e i)) hz

theorem positive_square (hk : IsKahler g J)
    (he : ∀ i k, g.inner x (e i) (e k) = if i = k then 1 else 0)
    (hu : g.inner x u u = 1)
    (h : ∀ a b : Vx, 0 ≤ test g J α δ a b) (hz : test g J α δ u v = 0) :
    (α+2*δ)^2 * overlap g J u v / 2 ≤ ∑ i, ∑ k,
      linePart R (j) u v (e i) (e k) ^ 2 := by
  obtain ⟨h₁,h₂⟩ := row_directions hk hu h hz
  have hh := add_le_add (line_square hk he hu hu v)
    (line_square hk he hu ((hk.orthogonal x u u).trans hu) v)
  rw [h₁,h₂] at hh
  unfold overlap
  linarith only [hh]

end AncientKRF.Paper.Orthogonal
end
