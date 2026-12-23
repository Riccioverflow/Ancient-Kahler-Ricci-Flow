import KRFRank.VerticalReaction
import KRFRank.TestContact

/-! # A test at a normalized pair, including changes of its length -/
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


local notation "Vx" => TangentSpace I x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "W" => weight g x u v
local notation "A" => vec4 (I := I) u (J x u) v (J x v)
variable {f : C^∞⟮I,M;ℝ⟯} {K b ε t C r N : ℝ}

def pairTest (ε K b L P w : ℝ) := L / w^2 + ε*boost K b (P/w)

theorem pair_support {L P y z w : ℝ} (hε : 0 ≤ ε) (hw : 0 < w)
    (h : pairTest ε K b (-y) z w ≤ pairTest ε K b (-L) P 1) :
    L*w^2 + ε*slope K b P*w*(z-P*w) ≤ y := by
  simp only [pairTest,one_pow,div_one] at h
  have hh := mul_le_mul_of_nonneg_left (boost_support K P (z/w) b) hε
  have he : -y / w^2 + ε*slope K b P * (z/w-P) ≤ -L := by linarith only [h,hh]
  field_simp at he
  linarith only [he]

theorem pair_extremum {a l p d : ℝ} {L P w β : ℝ → ℝ}
    (hw : w a = 1) (dw : HasDerivAt w d a) (dl : HasDerivAt L l a)
    (dp : HasDerivAt P p a) (db : HasDerivAt β r a)
    (hm : IsLocalMax (fun s => pairTest ε K (β s) (L s) (P s) (w s)) a) :
    l - 2 * L a * d + ε*slope K (β a) (P a) * (p-P a*d-r) = 0 := by
  have hn : w a ≠ 0 := hw ▸ one_ne_zero
  have hd := (dl.div (dw.pow 2) (pow_ne_zero 2 hn)).add
    (((((dp.div dw hn).sub db).const_mul K).exp).const_mul ε)
  have he := hm.hasDerivAt_eq_zero hd
  simp only [hw,one_pow,div_one] at he
  unfold slope boost
  norm_num [hw] at he
  linarith only [he]

def pairObjective (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (B : B₂) (f : Fn) (ε K b : ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  pairTest ε K (b+f x) (metricRm04 g x (vec4 u (J x u) v (J x v)))
    (formAt B x u v) (weight g x u v)

structure PairTouch (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (B : B₂)
    (f : Fn) {x : M} (u v : TangentSpace I x) (ε K b : ℝ) : Prop where
  unit : weight g x u v = 1
  pos : 0 < ε
  strict : 0 < K
  upper : ∀ y : M, ∀ z w, 0 < weight g y z w →
    pairObjective g J B f ε K b y z w ≤ pairObjective g J B f ε K b x u v

namespace PairTouch
variable (h : PairTouch g J B f u v ε K b)
include h

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem lower (hb : NonnegBK T (j)) : PairLower g J u v (formAt B x) (ε*slope K (b+f x) (formAt B x u v)) := by
  intro z w
  by_cases hw : 0 < weight g x z w
  · apply pair_support h.pos.le hw
    have he := h.upper x z w hw
    rw [pairObjective,pairObjective,h.unit] at he
    simpa only [bisec,paperRm,metricRm04StandardAt_apply,metricRm04_apply,neg_neg] using he
  rw [show weight g x z w = 0 from le_antisymm (not_lt.mp hw) (weight_nonneg g x z w)]
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero]
  exact hb z w

end PairTouch


end AncientKRF.TwoPlanes
end
