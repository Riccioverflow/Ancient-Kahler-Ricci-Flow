import KRFSphere.Exterior
import KRFSphere.Exclusion
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

/-! # The Levi form as an explicit exterior derivative -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Sphere
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
local notation "N" => Module.finrank ℝ E

variable [I.Boundaryless] {ρ : M → ℝ}

/-- The real symmetric form corresponding to ddᶜρ, with dᶜρ = -dρ ∘ J. -/
def levi (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (ρ : M → ℝ)
    (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  hessFun g ρ x + (hessFun g ρ x).compl₁₂ (J x) (J x)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem levi_apply (x : M) (v w : TangentSpace I x) :
    levi g J ρ x v w = hessFun g ρ x v w + hessFun g ρ x (J x v) (J x w) := rfl

theorem levi_primitive_value (hk : IsKahler g J) (hρ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ) :
    ∃ α : DifferentialForm I M 1,
      (∀ x v, α x (fun _ => v) = -mfderiv I 𝓘(ℝ,ℝ) ρ x (J x v)) ∧ ∀ x v w,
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
    change g.inner x (J x (gradFun g ρ x)) v = _
    have h := hk.orthogonal x (gradFun g ρ x) (J x v)
    rw [hk.square,map_neg,inner_gradFun] at h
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

theorem levi_primitive (hk : IsKahler g J) (hρ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ) :
    ∃ α : DifferentialForm I M 1, ∀ x v w,
      exteriorDerivative α x ![v,w] = levi g J ρ x (J x v) w := by
  obtain ⟨α,_,h⟩ := levi_primitive_value hk hρ
  exact ⟨α,h⟩

end AncientKRF.Sphere
end
