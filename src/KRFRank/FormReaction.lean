import KRFRank.FormSpectrum
import KRFRank.FormTrace

/-! # The curvature term in the Bochner identity for a Hermitian form -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯


variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {ρ : Fin (Module.finrank ℝ E) → ℝ}

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem FormClosed.rough_diagonal (h : FormClosed g J B) (hk : IsKahler g J)
    (hc : RiemannianMetricComplete g)
    (hs : ∀ a b, B x (vec2 a b) = B x (vec2 b a))
    (hj : ∀ a b, B x (vec2 (J x a) (J x b)) = B x (vec2 a b))
    (ht : ∀ y, metricTracePair0SAt g (B y) = c)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hr : ∀ i z, B x (vec2 (e i) z) = ρ i * g.inner x (e i) z)
    (i : Fin Rk) :
    roughLap0STensor g (metricNabla0S g (metricNabla0S g B) x) (vec2 (e i) (e i)) =
      ∑ j, (ρ i - ρ j) * bisec (paperRm g x) (J x) (e i) (e j) := by
  let D := metricNabla0S g (metricNabla0S g B) x
  let b := bisec (paperRm g x) (J x)
  have hv (j) := form_rotate_eigen hk hj (hr j)
  have hsum : (∑ j, (D (vec4 (e j) (e j) (e i) (e i)) +
      D (vec4 (J x (e j)) (J x (e j)) (e i) (e i)))) =
      ∑ j, (D (vec4 (e i) (e i) (e j) (e j)) +
        D (vec4 (J x (e i)) (J x (e i)) (e j) (e j)) +
        2 * ((ρ i - ρ j) * b (e i) (e j))) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc]
    exact h.bochner hk hc (u := e j) (v := e i) (c := ρ j) (d := ρ i)
      (fun z => (hs z _).trans (hr j z)) (fun z => (hs z _).trans (hv j z)) (hr i) (hv i)
  have hrot : roughLap0STensor g D (vec2 (e i) (e i)) =
      ∑ j, D (vec4 (J x (e j)) (J x (e j)) (e i) (e i)) :=
    rough_form_diag (e := e.map (hk.linearEquiv x))
      (fun j k => (hk.orthogonal x _ _).trans (he j k)) D _
  have h0 (w : TangentSpace I x) : (∑ j, D (vec4 w w (e j) (e j))) = 0 :=
    form_trace_second ht he w
  rw [Finset.sum_add_distrib,← rough_form_diag he,← hrot,Finset.sum_add_distrib,
    Finset.sum_add_distrib,h0,h0,zero_add,zero_add,← Finset.mul_sum,← two_mul] at hsum
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hsum

omit [BoundarylessManifold I M] in
theorem FormClosed.rough_identity (h : FormClosed g J B) (hk : IsKahler g J)
    (hc : RiemannianMetricComplete g)
    (hs : ∀ a b, B x (vec2 a b) = B x (vec2 b a))
    (hj : ∀ a b, B x (vec2 (J x a) (J x b)) = B x (vec2 a b))
    (ht : ∀ y, metricTracePair0SAt g (B y) = c)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hr : ∀ i z, B x (vec2 (e i) z) = ρ i * g.inner x (e i) z) :
    2 * inner0S g x 2 (roughLap0STensor g (metricNabla0S g (metricNabla0S g B) x)) (B x) =
      ∑ i, ∑ j, (ρ i - ρ j)^2 * bisec (paperRm g x) (J x) (e i) (e j) := by
  rw [form_inner_diag he hr]
  simp_rw [h.rough_diagonal hk hc hs hj ht he hr,Finset.sum_mul]
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hk.identities x).b_symm (e j) (e i)]
  ring

end AncientKRF.TwoPlanes
end
