import KRFRank.TurnDerivative
import KRFRank.ThirdDerivative

/-! # Divergence of the J-rotated Hessian -/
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

set_option maxHeartbeats 1000000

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
variable {s : ℕ}


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [I.Boundaryless] [CompleteSpace E] [T2Space M] in
theorem three_neg_mid (A : Tensor0SSpace 3 I x) (a b c : TangentSpace I x) :
    A (vec3 a (-b) c) = -A (vec3 a b c) := by
  have hu : Function.update (vec3 (I := I) a b c) 1 (-b) = vec3 (I := I) a (-b) c := by
    funext i; fin_cases i <;> rfl
  have hv : Function.update (vec3 (I := I) a b c) 1 b = vec3 (I := I) a b c := by
    funext i; fin_cases i <;> rfl
  have h := A.toMultilinearMap.map_update_neg (vec3 a b c) 1 b
  rw [hu,hv] at h
  exact h

omit [BoundarylessManifold I M] [I.Boundaryless] [CompleteSpace E] [T2Space M] in
theorem div_frame (A : Tensor0SSpace 3 I x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι ℝ (TangentSpace I x)}
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g A (fun _ : Fin 1 => v) = ∑ i, A (vec3 (b i) (b i) v) := by
  rw [← metricTraceFirstTwo0STensor_apply,orth_trace_slots (e := b) hb]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j; fin_cases j <;> rfl

theorem ricci_frame (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v w : TangentSpace I x) :
    ricciTensor g x v w = ∑ i, metricRm04 g x (vec4 (b i) v w (b i)) := by
  rw [ricciTensor_eq_orthonormal_trace g x v w b hb]
  apply Finset.sum_congr rfl
  intro i _
  change _ = metricRm04StandardAt g x (b i) v w (b i)
  rw [eq_inner_riem]
  exact g.symm x _ _

omit [BoundarylessManifold I M] in
theorem third_line (hk : IsKahler g J) (f : C^∞⟮I,M;ℝ⟯)
    (x : M) (p v : TangentSpace I x) :
    let W := gradientFun g f x
    let A := metricNabla0S g (turnField hk (HessField g f)) x
    A (vec3 p p v) + A (vec3 (J x p) (J x p) v) =
      -(metricRm04 g x (vec4 p v W p) + metricRm04 g x (vec4 (J x p) v W (J x p))) := by
  dsimp only
  rw [turnField_d1_two,turnField_d1_two,hk.square,three_neg_mid,← sub_eq_add_neg,third_diff,
    line_trace hk,neg_neg]
  have k := hk.identities x
  rw [k.pair,k.skew (J x v),paperRm,neg_neg]
  rfl

theorem turn_hess_div (hk : IsKahler g J) (f : C^∞⟮I,M;ℝ⟯)
    (x : M) (v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g (metricNabla0S g (turnField hk (HessField g f)) x)
      (fun _ : Fin 1 => v) = -ricciTensor g x v (gradientFun g f x) := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  let d := b.map (hk.linearEquiv x)
  have hd (i j) : g.inner x (d i) (d j) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (hb i j)
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [two_mul,mul_neg,two_mul]
  conv_lhs =>
    lhs; rw [div_frame _ (b := b) hb]
  conv_lhs =>
    rhs; rw [div_frame _ (b := d) hd]
  conv_rhs =>
    arg 1; lhs; rw [ricci_frame g x b hb]
  conv_rhs =>
    arg 1; rhs; rw [ricci_frame g x d hd]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => third_line hk f x (b i) v

end AncientKRF.TwoPlanes
end
