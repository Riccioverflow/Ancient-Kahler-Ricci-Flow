import KRFRank.VerticalReaction

/-! # The Hermitian inner product penalty and its averaged second variation -/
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


/-- Squared modulus of the Hermitian pairing of two real representatives. -/
def overlap (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    {x : M} (u v : TangentSpace I x) :=
  g.inner x v u ^ 2 + g.inner x v (J x u) ^ 2

def normalCost (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    {x : M} (u v a b : TangentSpace I x) :=
  (g.inner x a v + g.inner x b u)^2 + (g.inner x b (J x u) - g.inner x a (J x v))^2

theorem turn (hk : IsKahler g J) (u v : Vx) :
    g.inner x v (j u) = -g.inner x u (j v) := by
  have he := hk.orthogonal x v (j u)
  rw [hk.square,map_neg,g.symm x (j v) u] at he
  linarith

theorem overlap_pencil (hk : IsKahler g J) (u v a b : Vx) (t : ℝ) :
    overlap g J (t • u + a) (t • v + b) + overlap g J ((-t) • u + a) ((-t) • v + b) =
      2 * (t^4 * overlap g J u v + overlap g J a b + t^2 *
        (normalCost g J u v a b + 2 * (g.inner x v u * g.inner x b a +
          g.inner x v (j u) * g.inner x b (j a)))) := by
  simp only [overlap,normalCost,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,
    g.symm x v a, turn hk a v]
  ring

theorem cost_turn (hk : IsKahler g J) (u v a b : Vx) :
    normalCost g J u v (j a) (-j b) = normalCost g J u v a b := by
  unfold normalCost
  rw [g.symm x (j a) v,turn hk a v,map_neg,neg_apply,g.symm x (j b) u,
    turn hk b u,neg_apply,hk.orthogonal,hk.orthogonal]
  ring

/-- Nullity is imposed only after adding the squared Hermitian pairing. -/
structure Contact (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    {x : M} (T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ)
    (u v : TangentSpace I x) (α : ℝ) : Prop where
  kahler : IsKahler g J
  tensor : KahlerIdentities T (J x)
  hom : ∀ (t : ℝ) (a b z w : TangentSpace I x), T (t • a) b z w = t * T a b z w
  sign : ∀ a b, 0 ≤ bisec T (J x) a b + α * overlap g J a b
  zero : bisec T (J x) u v + α * overlap g J u v = 0

namespace Contact

theorem pencil (h : Contact g J T u v α) (a b : TangentSpace I x) :
    0 ≤ vertical T (J x) u v a b + α * (normalCost g J u v a b +
      2 * (g.inner x v u * g.inner x b a + g.inner x v (J x u) * g.inner x b (J x a))) := by
  let d := vertical T (J x) u v a b + α * (normalCost g J u v a b +
    2 * (g.inner x v u * g.inner x b a + g.inner x v (J x u) * g.inner x b (J x a)))
  let c := bisec T (J x) a b + α * overlap g J a b
  have H (t : ℝ) : 0 ≤ c + t^2 * d := by
    have hh := add_nonneg (h.sign (t • u + a) (t • v + b))
      (h.sign ((-t) • u + a) ((-t) • v + b))
    rw [add_add_add_comm,← mul_add,h.tensor.scale_pencil h.hom,overlap_pencil h.kahler] at hh
    unfold c d
    linarith only [hh,congrArg (fun z : ℝ => t^4*z) h.zero]
  change 0 ≤ d
  by_contra! hd
  let t := c/(-d)+1
  have ht : 1 ≤ t := le_add_of_nonneg_left (div_nonneg (h.sign _ _) (neg_nonneg.mpr hd.le))
  have he : (t-1)*(-d) = c := by
    unfold t
    rw [add_sub_cancel_right,div_mul_cancel₀ _ (by linarith)]
  have hlt : t-1 < t^2 := by nlinarith
  linarith only [he,H t,mul_lt_mul_of_pos_right hlt (neg_pos.mpr hd)]

theorem averaged (h : Contact g J T u v α) (a b : TangentSpace I x) :
    0 ≤ bisec T (J x) v a + bisec T (J x) u b - 2 * antiPart T (J x) u v a b +
      α * normalCost g J u v a b := by
  have hh := add_nonneg (h.pencil a b) (h.pencil (J x a) (-J x b))
  rw [add_add_add_comm,h.tensor.vertical_average,cost_turn h.kahler,
    map_neg,neg_apply,neg_apply,h.kahler.orthogonal,h.kahler.orthogonal] at hh
  linarith only [hh]

end Contact

end AncientKRF.Paper.Orthogonal
end
