import KRFRank.PairSecond
import KRFJets.Regular
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule

/-! # Second derivative of a scalar upper support along a geodesic -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


variable [I.Boundaryless] [T2Space M]
open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
variable {f : M → ℝ}

omit [I.Boundaryless] [T2Space M] in
theorem scalar_deriv (g : SmoothRiemannianMetric I M) {t : ℝ}
    (hfmd : MDifferentiableAt I Iᵣ f (γ t)) (hγmd : MDifferentiableAt Iᵣ I γ t) :
    HasDerivAt (f ∘ γ)
      (g.inner (γ t) (gradientFun g f (γ t)) (mfderiv Iᵣ I γ t (1 : ℝ))) t := by
  apply (mdifferentiableAt_iff_differentiableAt.mp (hfmd.comp t hγmd)).hasDerivAt.congr_deriv
  let e : TangentSpace 𝓘(ℝ, ℝ) t :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  have he : e = (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hd : deriv (f ∘ γ) t = mvfderiv 𝓘(ℝ, ℝ) (f ∘ γ) t e := by
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    change deriv (f ∘ γ) t =
      fderiv ℝ (f ∘ γ) t (NormedSpace.fromTangentSpace (𝕜 := ℝ) t e)
    rw [show NormedSpace.fromTangentSpace (𝕜 := ℝ) t e = 1 by
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).apply_symm_apply 1,
      fderiv_apply_one_eq_deriv]
  rw [hd, mvfderiv_comp_apply t hfmd hγmd e, he]
  exact (inner_gradientFun (I := I) g f (γ t)
    ((mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] TangentSpace I (γ t)) 1)).symm


theorem scalar_second (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    (hf : Regular g (γ 0) f) :
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    AtSecond (f ∘ γ)
      (g.inner (γ 0) (leviCivitaConnection g (gradientFun g f) (γ 0) w) w) := by
  let D := fun s : ℝ => mfderiv Iᵣ I γ s (1:ℝ)
  have hd : Stationary g γ D 0 := by
    have hv : Coordinates.IsSmoothVariation (I := I) (fun _ => γ) :=
      ((hγ.of_le (by decide : ((8:ℕ) : WithTop ℕ∞) ≤ ∞)).comp contMDiff_snd)
    exact ⟨FirstVariation.velocityField_chartRep_differentiableAt (I := I) (fun _ => γ) hv 0,
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ 0
        (hγ.contMDiffAt.of_le (by decide)) (hgeo 0)⟩
  let G := fun s => gradientFun g f (γ s)
  have hg : DifferentiableAt ℝ (chartRepAt (I := I) γ G 0) 0 :=
    ((mdifferentiableAt_tangentField_iff (V := G)).mp
      (hf.grad.comp 0 (hγ.mdifferentiableAt (by simp)))).2
  refine ⟨fun s => g.inner (γ s) (G s) (D s),?_,?_⟩
  · filter_upwards [hγ.continuous.continuousAt.eventually hf.first] with s hs
    exact scalar_deriv g hs (hγ.mdifferentiableAt (by simp))
  have hv := FirstVariation.inner_deriv_at (I := I) (by decide : 1 ≤ ∞) g γ G D 0
    hγ.contMDiffAt hg hd.1
  have he := Covariant.covDerivAlong_eq_leviCivita_of_eventuallyEq g γ 0
    (hγ.contMDiffAt.of_le (by decide)) (V := G) hf.grad EventuallyEq.rfl
  rw [hd.2,map_zero,add_zero,he] at hv
  exact hv

theorem subtract_second {p q : ℝ → ℝ} {a b : ℝ} (hp : AtSecond p a) (hq : AtSecond q b)
    (c : ℝ) : AtSecond (fun s => p s - q s * c) (a - b * c) := by
  obtain ⟨l,hl,h₁⟩ := hp
  obtain ⟨m,hm,h₂⟩ := hq
  refine ⟨fun s => l s - m s * c,?_,h₁.sub (h₂.mul_const c)⟩
  filter_upwards [hl,hm] with s hs ht
  exact hs.sub (ht.mul_const c)

end AncientKRF.Paper.Orthogonal
end
