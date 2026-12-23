import KRFRank.SolitonSlots
import KRFRank.SolitonWeights

/-! # The Ricci Hessian on a weight direction at a critical point -/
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

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem soliton_dRic_slots (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f σ) (X V : VF) (y : M) :
    dRic g y (X y) (V y) (V y) =
      metricRm04 g y (vec4 (V y) (J y (V y)) (J y (X y)) (gradG g f y)) := by
  rw [soliton_dRic hk hc hs,(hk.identities y).line_diag (paperRm_smul g y)]
  have he := (hk.identities y).moveJ_last (V y) (J y (V y)) (X y) (gradientFun g f y)
  rw [← neg_eq_iff_eq_neg] at he
  unfold paperRm at he
  rw [neg_neg] at he
  exact he.symm

theorem weight_hessian (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f 1) (hp : gradientFun g f x = 0)
    (hw : Weight g x u c) (v : TangentSpace I x) :
    metricNabla0S g (metricNabla0S g (metricRicci g)) x (vec4 u u v v) =
      c * bisec (paperRm g x) (J x) v u := by
  obtain ⟨X,hx,hX⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x u
  obtain ⟨V,hv,hV⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x v
  subst u v
  rw [← normal_dRic g V X x hV hX]
  let W : Fin 4 → VF := ![V,hk.rotate V,hk.rotate X,gradG g f]
  have he (y : M) : dRic g y (X y) (V y) (V y) = metricRm04 g y (fun j => W j y) := by
    have hv : (fun j => W j y) = vec4 (I := I) (V y) (J y (V y)) (J y (X y)) (gradG g f y) := by
      funext i; fin_cases i <;> rfl
    rw [hv,soliton_dRic_slots hk hc hs]
  have hz : W 3 x = 0 := hp
  have hd : metricCov g (W 3) x (X x) = c • X x := by
    change leviCivitaConnection g (gradG g f) x (X x) = _
    rw [shift_gradient hs,hw,sub_smul]
    abel
  have hw' : Function.update (fun i => W i x) 3 (c • X x) =
      vec4 (I := I) (V x) (J x (V x)) (J x (X x)) (c • X x) := by
    funext i; fin_cases i <;> rfl
  simp_rw [he]
  rw [derivative_zero_slot g (metricRm04 g) W X x 3 hz,hd,hw']
  have ha := (hk.identities x).moveJ_last (V x) (J x (V x)) (X x) (c • X x)
  rw [← neg_eq_iff_eq_neg] at ha
  unfold paperRm at ha
  rw [neg_neg] at ha
  refine ha.trans ?_
  exact ((hk.identities x).bisectionRow (paperRm_smul g x) (V x) (X x)).map_smul c (X x)


end AncientKRF.TwoPlanes
end
