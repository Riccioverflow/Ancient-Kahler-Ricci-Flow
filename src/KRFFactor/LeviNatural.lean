import KRFSphere.Levi
import DifferentialGeometry.Geometry.DifferentialForm.Pullback

/-! # Naturality of the Levi form under a holomorphic projection -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

open Sphere
variable [I.Boundaryless] {ρ : M → ℝ}
open DifferentialGeometry.DifferentialForm (pullback pullback_apply exteriorDerivative_pullback)

theorem dc_form (hk : IsKahler g J) (hρ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ) :
    ∃ α : DifferentialForm I M 1,
      (∀ x v, α x ![v] = -mvfderiv (I := I) ρ x (J x v)) ∧ ∀ x v w,
      exteriorDerivative α x ![v,w] = levi g J ρ x (J x v) w := by
  let Y := fun x => gradFun g ρ x
  have hY : ContMDiff I I.tangent ∞ (T% Y) := gradFun_contMDiff_total g hρ
  let X := fun x => J x (Y x)
  have hX := hk.smooth Y hY
  let θ := fun x => g.inner x (X x)
  have hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) :=
    ContMDiff.clm_bundle_apply (b := id) (E₁ := TangentSpace I)
      (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
      (F₁ := E) (F₂ := E →L[ℝ] ℝ) (ϕ := g.inner) (v := X) g.contMDiff hX
  have hd := dual_derivative g hθ (X := X) hX (fun _ _ => rfl)
  refine ⟨ofCotangent θ hθ,?_,fun x v w => ?_⟩
  · intro x v
    change g.inner x (J x (Y x)) v = _
    rw [← gradFun_metricDual_mvfderiv g]
    have h := hk.orthogonal x (Y x) (J x v)
    rw [hk.square,map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  rw [exteriorDerivative_ofCotangent_apply (leviCivitaConnection g),hd,hd,
    leviCivitaConnection_torsion_eq_zero]
  have he (a b : TangentSpace I x) :
      g.inner x ((leviCivitaConnection g).toFun X x a) b =
        -hessFun g ρ x a (J x b) := by
    unfold X
    rw [hk.parallel Y hY,hessFun_eq_cov_grad g hρ]
    have h := hk.orthogonal x ((leviCivitaConnection g).toFun Y x a) (J x b)
    rw [hk.square,map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  rw [he,he,levi_apply,hk.square,map_neg,LinearMap.neg_apply,
    hessFun_symm_of_boundaryless g hρ x w (J x v)]
  simp
  ring


variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {X : Type*} [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]
  [T2Space X] {q : SmoothRiemannianMetric 𝓘(ℝ,D) X} {B : TangentJ 𝓘(ℝ,D) X}
  {pr : M → X} {f : X → ℝ}

theorem levi_natural (hk : IsKahler g J) (hb : IsKahler q B)
    (hpr : ContMDiff I 𝓘(ℝ,D) ∞ pr)
    (hJ : ∀ x v, mfderiv I 𝓘(ℝ,D) pr x (J x v) = B (pr x) (mfderiv I 𝓘(ℝ,D) pr x v))
    (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ f) (x : M) (v w : TangentSpace I x) :
    levi g J (f ∘ pr) x v w = levi q B f (pr x)
      (mfderiv I 𝓘(ℝ,D) pr x v) (mfderiv I 𝓘(ℝ,D) pr x w) := by
  obtain ⟨α,hα,ha⟩ := dc_form hb hf
  obtain ⟨β,hβ,hb'⟩ := dc_form hk (hf.comp hpr)
  have he : β = pullback pr hpr α := by
    ext y z
    have hz : z = ![z 0] := by funext i; fin_cases i; rfl
    conv_lhs => rw [hz]
    rw [hβ,pullback_apply]
    change -mvfderiv (I := I) (f ∘ pr) y (J y (z 0)) =
      α (pr y) (fun i => mfderiv I 𝓘(ℝ,D) pr y (z i))
    rw [show (fun i => mfderiv I 𝓘(ℝ,D) pr y (z i)) = ![mfderiv I 𝓘(ℝ,D) pr y (z 0)]
      by funext i; fin_cases i; rfl,hα]
    rw [mvfderiv_comp_apply y (hf.mdifferentiableAt (by decide))
      (hpr.mdifferentiableAt (by decide)),hJ]
  have hv := hb' x (J x v) w
  rw [he,← exteriorDerivative_pullback,pullback_apply,hk.square,LinearMap.map_neg,
    LinearMap.neg_apply] at hv
  change exteriorDerivative α (pr x) (fun i => mfderiv I 𝓘(ℝ,D) pr x (![J x v,w] i)) = _ at hv
  rw [show (fun i => mfderiv I 𝓘(ℝ,D) pr x (![J x v,w] i)) =
    ![mfderiv I 𝓘(ℝ,D) pr x (J x v),mfderiv I 𝓘(ℝ,D) pr x w] by funext i; fin_cases i <;> rfl,
    ha,hJ,hb.square,LinearMap.map_neg,LinearMap.neg_apply] at hv
  exact neg_injective hv.symm

end AncientKRF.Factor
end
