import KRFRank.PairTouch
import KRFRank.PairCancel

/-! # Time and fiber derivatives at a common maximum -/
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

set_option maxHeartbeats 2500000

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

open DifferentialGeometry.RicciFlow


def formRate (g : SmoothRiemannianMetric I M) (B : B₂) (x : M) (u v : TangentSpace I x) : ℝ :=
  formAt B x (ricciSharp g x u) v + formAt B x u (ricciSharp g x v)

omit [I.Boundaryless] [CompleteSpace E] in
theorem form_path (g : SmoothRiemannianMetric I M) (B : B₂) (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun s => formAt B x (ricPath g x u s) (ricPath g x v s))
      (formRate g B x u v) 0 := by
  have hd := hasDerivAt_id' (0:ℝ)
  have h := ((hd.mul_const (formRate g B x u v)).const_add (formAt B x u v)).add
    ((hd.pow 2).mul_const (formAt B x (ricciSharp g x u) (ricciSharp g x v)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · norm_num
  filter_upwards with s
  simp only [ricPath,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    formRate,Pi.add_apply,Pi.pow_apply]
  ring

theorem PairTouch.drift (h : PairTouch g J B f u v ε K b) (hk : IsKahler g J) :
    ricciDrift g x (A) - 2 * metricRm04 g x (A) * rate g x u v +
      ε*slope K (b+f x) (formAt B x u v) *
        (formRate g B x u v - formAt B x u v * rate g x u v) = 0 := by
  have hd : HasDerivAt (fun s => weight g x (ricPath g x u s) (ricPath g x v s))
      (rate g x u v) 0 := (length_path g x u).add (length_path g x v)
  have h0 (w : Vx) : ricPath g x w 0 = w := by simp [ricPath]
  have hw : weight g x (ricPath g x u 0) (ricPath g x v 0) = 1 := by rw [h0,h0,h.unit]
  have hm : IsLocalMax (fun s => pairObjective g J B f ε K b x
      (ricPath g x u s) (ricPath g x v s)) 0 := by
    filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds (zero_lt_one.trans_eq hw.symm))] with s hs
    rw [h0,h0]
    exact h.upper x _ _ hs
  have he := pair_extremum (w := fun s => weight g x (ricPath g x u s) (ricPath g x v s)) hw hd (line_drift hk x u v) (form_path g B x u v)
    (hasDerivAt_const (0:ℝ) (b+f x)) (K := K) (ε := ε) hm
  simpa only [h0,sub_zero] using he

variable [SigmaCompactSpace M] {F : AncientFlow I M}

theorem PairTouch.evolution (ht : t < 0) (hk : IsKahler (F.S.metric t) J)
    (h : PairTouch (F.S.metric t) J B f u v ε K (b+N*(t-r)^2))
    (hm : IsLocalMax (fun s => pairObjective (F.S.metric s) J B f ε K (b+N*(s-r)^2) x u v) t) :
    let g := F.S.metric t
    roughLap0SField g (metricRm04 g) x (A) -
      2 * curvatureQuadraticCombination g (metricRm04 g) x (A) +
      ε*slope K (b+N*(t-r)^2+f x) (formAt B x u v) * (formRate g B x u v - 2*N*(t-r)) = 0 := by
  let g := F.S.metric t
  have he : HasDerivAt (fun s => metricRm04 (F.S.metric s) x (A))
      (roughLap0SField g (metricRm04 g) x (A) -
        2 * curvatureQuadraticCombination g (metricRm04 g) x (A) - ricciDrift g x (A)) t :=
    riemann_hasDerivAt_of_solution F.S F.onPast ⟨t,ht⟩ x (A)
  have db : HasDerivAt (fun s => b+N*(s-r)^2+f x) (2*N*(t-r)) t := by
    apply ((((((hasDerivAt_id' t).sub_const r).pow 2).const_mul N).const_add b).add_const
      (f x)).congr_deriv
    norm_num
    ring
  have hs := pair_extremum (w := fun s => weight (F.S.metric s) x u v) h.unit (weight_time F ht x u v) he
    (hasDerivAt_const t (formAt B x u v)) db (K := K) (ε := ε) hm
  have hd := h.drift hk
  dsimp only [g] at hs ⊢
  linarith only [hd,hs]


end AncientKRF.TwoPlanes
end
