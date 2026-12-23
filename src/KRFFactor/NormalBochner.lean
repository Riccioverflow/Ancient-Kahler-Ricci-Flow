import KRFFactor.PairingForm
import KRFSphere.TraceZero

/-! # A Bochner identity on directions killed by the Levi form -/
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
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

open Sphere
variable [I.Boundaryless] {f : M → ℝ}

omit [CompleteSpace E] in
theorem gradient_rotate (hk : IsKahler g J) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (x : M) (v : TangentSpace I x) (hv : ∀ w, levi g J f x v w = 0) :
    (leviCivitaConnection g).toFun (gradFun g f) x (J x v) =
      -J x ((leviCivitaConnection g).toFun (gradFun g f) x v) := by
  apply LeviCivita.Koszul.eq_of_inner_eq g (x := x)
  intro w
  have he := hv (J x w)
  rw [levi_apply,hk.square,map_neg,hessFun_eq_cov_grad g hf,hessFun_eq_cov_grad g hf] at he
  have h := hk.orthogonal x ((leviCivitaConnection g).toFun (gradFun g f) x v) (J x w)
  rw [hk.square,map_neg] at h
  rw [map_neg,neg_apply]
  linarith

theorem normal_bochner (hk : IsKahler g J) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    ∃ α : DifferentialForm I M 1, ∀ x v, (∀ w, levi g J f x v w = 0) →
      exteriorDerivative α x ![v,J x v] =
        bisec (paperRm g x) (J x) v (gradFun g f x) +
          2 * g.inner x ((leviCivitaConnection g).toFun (gradFun g f) x v)
            ((leviCivitaConnection g).toFun (gradFun g f) x v) := by
  let Y := gradFun g f
  have hY : ContMDiff I I.tangent ∞ (T% Y) := gradFun_contMDiff_total g hf
  let Z := fun x => J x (Y x)
  let X := covApply (leviCivitaConnection g) Z Y
  have hX : ContMDiff I I.tangent ∞ (T% X) :=
    covApply_contMDiff (leviCivitaConnection g) (hk.smooth Y hY) hY
  let θ := fun x => g.inner x (X x)
  have hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) :=
    ContMDiff.clm_bundle_apply (b := id) (E₁ := TangentSpace I)
      (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
      (F₁ := E) (F₂ := E →L[ℝ] ℝ) (ϕ := g.inner) (v := X) g.contMDiff hX
  have he (x : M) (v : TangentSpace I x) :
      θ x v = g.inner x ((leviCivitaConnection g).toFun Y x v) (Z x) := by
    have hs := hessFun_symm_of_boundaryless g hf x (Z x) v
    rw [hessFun_eq_cov_grad g hf,hessFun_eq_cov_grad g hf] at hs
    exact hs
  refine ⟨(-1:ℝ) • ofCotangent θ hθ,fun x v hv => ?_⟩
  rw [DifferentialForm.exteriorDerivative_smul]
  change (-1:ℝ) * exteriorDerivative (ofCotangent θ hθ) x ![v,J x v] = _
  rw [pairing_derivative g hθ hY (hk.smooth Y hY) he]
  dsimp only [bisec,paperRm,Y]
  rw [eq_inner_riem,g.symm x (J x (gradFun g f x)),hk.parallel _ hY,hk.parallel _ hY,
    gradient_rotate hk hf x v hv,map_neg,neg_apply,map_neg,hk.square,hk.orthogonal]
  simp only [neg_neg,Y]
  ring

end AncientKRF.Factor
end
