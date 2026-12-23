import KRFRank.BlockCommutation
import KRFRank.SupportEntries

/-! # Separation of distinct commuting orthogonal projections -/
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


omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
theorem NullBlock.eq_of_close (hP : NullBlock g J (x := x) P)
    (hQ : NullBlock g J (x := x) Q) (hc : ∀ u, P (Q u) = Q (P u))
    {f : Fin Rk → Vx} (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (he : ∑ i, ∑ j, |g.inner x (P (f i)) (f j) - g.inner x (Q (f i)) (f j)| < 1) :
    P = Q := by
  let H (L : EndX) : Vx →ₗ[ℝ] Vx →ₗ[ℝ] ℝ :=
    { toFun := fun u => (g.inner x (L u)).toLinearMap
      map_add' := fun a b => by ext z; simp
      map_smul' := fun r a => by ext z; simp }
  have hd (w : Vx) (hw : P w - Q w = w ∨ P w - Q w = -w) : w = 0 := by
    by_contra hn
    obtain ⟨a,_,ha⟩ := unit_scale hn g
    have hl : |g.inner x (P (a • w)) (a • w) - g.inner x (Q (a • w)) (a • w)| < 1 :=
      (abs_form_le_entries hf (H P - H Q) ha).trans_lt he
    rw [← sub_apply,← map_sub,map_smul P,map_smul Q,← smul_sub] at hl
    rcases hw with hh | hh
    · rw [hh,ha,abs_one] at hl
      exact lt_irrefl _ hl
    rw [hh,smul_neg,map_neg,neg_apply,ha,abs_neg,abs_one] at hl
    exact lt_irrefl _ hl
  ext u
  have ha : P u - Q (P u) = 0 := by
    apply hd
    left
    rw [map_sub,map_sub,hc (P u),hP.idem,hQ.idem,sub_self,sub_zero]
  have hb : Q u - P (Q u) = 0 := by
    apply hd
    right
    rw [map_sub,map_sub,← hc (Q u),hQ.idem,hP.idem,sub_self,zero_sub]
  exact (sub_eq_zero.mp ha).trans ((hc u).symm.trans (sub_eq_zero.mp hb).symm)


end AncientKRF.TwoPlanes
end
