import KRFRank.BlockCarry

/-! # Smooth extension of a block projection on a common neighborhood -/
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
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

open Holonomy
open DifferentialGeometry.Geometry.Metric
local notation "Vx" => TangentSpace I x
local notation "EndX" => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Jx" => LinearMap.toContinuousLinearMap (J x)
variable {U : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ}

variable {P Q : TangentSpace I x →L[ℝ] TangentSpace I x}

open Continuation
variable {y z₀ : M} {s : Set M} {X : Fin (Module.finrank ℝ E) → SmoothField I M}
local notation "FEnd" => E →L[ℝ] E

omit [CompleteSpace E] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem action_components (P : EndX) {f : Fin Rk → TangentSpace I x}
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    g.inner x (P u) v =
      ∑ j, ∑ i, g.inner x (f j) v * (g.inner x (f i) u *
        g.inner x (P (f i)) (f j)) := by
  have hi : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (g.inner x (f i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,hf] using hh
  have hdim : Fintype.card (Fin Rk) = Module.finrank ℝ (TangentSpace I x) := Fintype.card_fin _
  let b := basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have hb : ⇑b = f := coe_basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by rwa [hb]
  have hc (w : TangentSpace I x) : ∑ i, g.inner x (f i) w • f i = w := by
    simpa only [hb] using orth_coordinates b ho w
  conv_lhs => rw [← hc u,← hc v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]


def BlockGerm (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (f : M → FEnd) : Prop :=
  ∀ᶠ y in 𝓝 x, NullBlock g J (x := y) (f y) ∧
    ∀ U V : SmoothField I M, ContMDiffAt I Iᵣ ∞ (fun z => g.inner z (f z (U z)) (V z)) y

omit [BoundarylessManifold I M] [T2Space M] [I.Boundaryless] in
theorem BlockFrame.extend (h : BlockFrame g J s X) (ho : IsOpen s) (hx : x ∈ s)
    (hp : NullBlock g J (x := x) P) :
    ∃ f : M → FEnd, Branch (BlockGerm g J) s f ∧ f x = P := by
  let C := fun i j => g.inner x (P (X i x)) (X j x)
  have he (y : M) : ∃ L : FEnd, y ∈ s → NullBlock g J (x := y) L ∧
      (y = x → L = P) ∧ ∀ i j, g.inner y (L (X i y)) (X j y) = C i j := by
    by_cases hy : y ∈ s
    · by_cases hxy : y = x
      · subst y
        exact ⟨P,fun _ => ⟨hp,fun _ => rfl,fun _ _ => rfl⟩⟩
      obtain ⟨A,hA,ha⟩ := h.move x hx y hy
      refine ⟨carry A P,fun _ => ⟨hA.block hp,fun h => (hxy h).elim,fun i j => ?_⟩⟩
      rw [← ha,← ha]
      exact (congrArg (fun w => g.inner y w (A (X j x)))
        (carry_action A P (X i x))).trans (hA.inner _ _)
    exact ⟨0,fun h => (hy h).elim⟩
  choose f hf using he
  refine ⟨f,fun y hy => ?_,(hf x hx).2.1 rfl⟩
  filter_upwards [ho.mem_nhds hy] with z hz
  refine ⟨(hf z hz).1,fun U V => ?_⟩
  have hs : ContMDiff I Iᵣ ∞ (fun y => ∑ j, ∑ i, g.inner y (X j y) (V y) *
      (g.inner y (X i y) (U y) * C i j)) := by
    apply contMDiff_finsetSum
    intro j _
    apply contMDiff_finsetSum
    intro i _
    exact (Metric.contMDiff_metric_inner g (X j) V).mul
      ((Metric.contMDiff_metric_inner g (X i) U).mul contMDiff_const)
  refine (hs z).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hz] with w hw
  refine (action_components (x := w) (f w) (f := fun i => X i w) (h.orth w hw) (U w) (V w)).trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun r => g.inner w (X j w) (V w) * (g.inner w (X i w) (U w) * r))
    ((hf w hw).2.2 i j)


end AncientKRF.TwoPlanes
end
