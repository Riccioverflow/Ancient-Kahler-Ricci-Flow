import KRFRank.ExtremeWeights

/-! # The Hessian quadratic form in a real weight basis -/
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


variable {f : C^∞⟮I,M;ℝ⟯} {σ : ℝ}


open TensorNabla.Iterated
open HomBundle.General

local notation "VF" => SmoothField I M
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)

open Soliton
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Metric.SolutionBasic
omit [BoundarylessManifold I M] in
theorem StrictBK.nonnegative (hb : StrictBK g J) (hk : IsKahler g J) (x : M) :
    BKAt g J x := by
  apply (complexBK_iff (hk.identities x)).mpr
  intro u v
  have hz (w : TangentSpace I x) : bisec (paperRm g x) (J x) 0 w = 0 := by
    unfold bisec
    have hh := (hk.identities x).add 0 0 (J x 0) w (J x w)
    rw [zero_add] at hh
    linarith only [hh]
  by_cases hu : u = 0
  · rw [hu,hz]
  by_cases hv : v = 0
  · rw [(hk.identities x).b_symm,hv,hz]
  exact (hb _ _ _ hu hv).le

theorem weight_basis (hk : IsKahler g J) (hb : StrictBK g J) (x : M) :
    ∃ (e : Module.Basis (Fin Rk) ℝ (TangentSpace I x)) (r : Fin Rk → ℝ),
      (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ i, Weight g x (e i) (r i) := by
  obtain ⟨e,d,he,hr,_⟩ := hk.ricci_eigenframe x (hb.nonnegative hk x)
  refine ⟨e,fun i => 1/2 - d i,he,fun i => ?_⟩
  apply inner_ext_at g x
  intro w
  rw [inner_ricciSharp,map_smul,smul_apply,smul_eq_mul,sub_sub_cancel,
    ← inner_ricEndoRaisedFib,hr,map_smul,smul_apply,smul_eq_mul]

omit [CompleteSpace E] in
theorem weight_hess_eval (hs : gradientRicciSoliton g f 1) (hu : Weight g x u c)
    (v : TangentSpace I x) : hessFun g f x u v = c * g.inner x u v := by
  have h := hs x u v
  rw [← inner_ricciSharp,hu,map_smul,smul_apply,smul_eq_mul] at h
  linarith only [h]

omit [CompleteSpace E] in
theorem hess_weight_sum (hs : gradientRicciSoliton g f 1) {r : Fin Rk → ℝ}
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hr : ∀ i, Weight g x (e i) (r i)) (v : TangentSpace I x) :
    hessFun g f x v v = ∑ i, r i * (g.inner x (e i) v)^2 := by
  have hh (i) : hessFun g f x v (e i) = r i * g.inner x (e i) v := by
    rw [hessFun_symm_of_boundaryless g f.contMDiff x v (e i)]
    exact weight_hess_eval hs (hr i) v
  conv_lhs => arg 2; rw [← orth_coordinates e he v]
  simp only [map_sum,map_smul,smul_eq_mul,hh]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end AncientKRF.TwoPlanes
end
