import FullKRF.ObcShift

/-! # First variation of the penalty in the second vector -/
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


variable [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]

/-- The vanishing derivative in the second argument determines a full
row of the bisectional tensor. -/
theorem row (hk : IsKahler g J) (hu : g.inner x u u = 1)
    (h : ∀ a b : Vx, 0 ≤ test g J α δ a b) (hz : test g J α δ u v = 0)
    (z : Vx) :
    linePart (paperRm g x) (j) u v u z + δ*g.inner x v z +
      (α+δ)*(g.inner x v u * g.inner x z u +
        g.inner x v (j u) * g.inner x z (j u)) = 0 := by
  let R := paperRm g x
  let k := hk.identities x
  let L := linePart R (j) u v u z + δ*g.inner x v z +
    (α+δ)*(g.inner x v u * g.inner x z u + g.inner x v (j u) * g.inner x z (j u))
  have he : linePart R (j) u v u z = R v (j z) u (j u) := by
    have hh : R u u v z = 0 := by unfold R; linarith only [k.skew u u v z]
    rw [linePart,hh,zero_add]
    exact k.pair _ _ _ _
  have hh (t : ℝ) : 0 ≤ test g J α δ u z + 2*L*t := by
    have h₁ := h u (t • v+z)
    unfold L
    rw [he]
    unfold R
    unfold test mass overlap at hz h₁ ⊢
    rw [k.b_symm u (t • v + z),k.b_add,k.bisec_smul (paperRm_smul g x),
      k.b_symm v u,k.b_symm z u,paperRm_smul g x] at h₁
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,
      g.symm x z v,hu] at hz h₁ ⊢
    linarith only [h₁,congrArg (fun a : ℝ => t^2*a) hz]
  change L = 0
  by_contra he'
  have h₁ := hh ((-test g J α δ u z-1)/(2*L))
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero he')] at h₁
  linarith

theorem row_directions (hk : IsKahler g J) (hu : g.inner x u u = 1)
    (h : ∀ a b : Vx, 0 ≤ test g J α δ a b) (hz : test g J α δ u v = 0) :
    linePart (paperRm g x) (j) u v u u = -(α+2*δ)*g.inner x v u ∧
    linePart (paperRm g x) (j) u v u (j u) = -(α+2*δ)*g.inner x v (j u) := by
  have h₀ : g.inner x u (j u) = 0 := by linarith only [turn hk u u]
  have ha := row hk hu h hz u
  have hb := row hk hu h hz (j u)
  rw [g.symm x (j u) u,hk.orthogonal] at hb
  rw [hu,h₀] at ha hb
  constructor <;> linarith

end AncientKRF.Paper.Orthogonal
end
