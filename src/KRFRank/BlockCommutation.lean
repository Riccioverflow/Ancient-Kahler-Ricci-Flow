import KRFRank.NullBlock

/-! # The block projections commute in positive Ricci curvature -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

open Holonomy
open DifferentialGeometry.Geometry.Metric
local notation "Vx" => TangentSpace I x
local notation "EndX" => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Jx" => LinearMap.toContinuousLinearMap (J x)
variable {U : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ}

variable {P Q : TangentSpace I x →L[ℝ] TangentSpace I x}


omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
theorem move_across (h : KahlerIdentities T (j))
    (hm : ∀ u v a b, T a b (P u) (v - P v) = 0) :
    (∀ u v a b, T (P u) v a b = T u (P v) a b) ∧
    (∀ u v a b, T (P u) v a b = T u v (P a) b) := by
  have he (u v a b : Vx) : T (P u) v a b = T (P u) (P v) a b := by
    have hz := hm u v a b
    rw [h.pair,sub_eq_add_neg,h.add₂,h.neg₂] at hz
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hz)
  have hf (u v a b : Vx) : T (P u) v a b = T u (P v) a b := by
    rw [he u v,h.skew (P u),h.skew u,he v u]
  have hl (u v a b : Vx) : T u v (P a) b = T u v a (P b) := by
    rw [h.pair u,hf,h.pair]
  refine ⟨hf,fun u v a b => ?_⟩
  have h₁ := h.cyclic (P u) v a b
  have h₂ := h.cyclic u (P v) a b
  have h₃ := h.cyclic u v (P a) b
  have h₄ := h.cyclic u v a (P b)
  rw [← hf a,hl] at h₁
  rw [← hf u,hl] at h₂
  rw [← hf v,hl] at h₃
  rw [hl]
  linarith only [h₁,h₂,h₃,h₄]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M} {t : ℝ}

theorem NullBlock.commute (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (hr : ∀ w : Vx, w ≠ 0 → 0 < ricciTensor (F.S.metric t) x w w)
    (hP : NullBlock (F.S.metric t) J (x := x) P)
    (hQ : NullBlock (F.S.metric t) J (x := x) Q) (u : Vx) : P (Q u) = Q (P u) := by
  have h := (hk t ht.le).identities x
  have h₁ := (move_across (P := P) h (fun v w a b =>
    ((null_pair hk hb ht).mp (hP.mixed v w) a b).1)).1
  have h₂ := (move_across (P := Q) h (fun v w a b =>
    ((null_pair hk hb ht).mp (hQ.mixed v w) a b).1)).2
  by_contra hn
  have hp := AncientFlow.positive_bisec_self hk hb ht (hr _ (sub_ne_zero.mpr hn))
  unfold bisec at hp
  rw [sub_eq_add_neg,h.add,h.neg₁,h₁,h₂,h₂,h₁,add_neg_cancel] at hp
  exact lt_irrefl _ hp


end AncientKRF.TwoPlanes
end
