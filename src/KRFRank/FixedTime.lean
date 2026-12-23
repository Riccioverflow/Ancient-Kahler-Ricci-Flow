import KRFRank.FixedGeodesic
import KRFRank.ParallelSegment

/-! # A return time of the tangent direction fixes the whole geodesic -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {b : ℝ}

omit [ConnectedSpace M] [CompactSpace M] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
    [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem fixed_velocity (hc : ContMDiff Iᵣ I₁ ∞ γ) (hh : ∀ t, A (γ t) = γ t) (b : ℝ) :
    (mfderiv I₁ I₁ A (γ b) (velocity (I := I₁) γ b) : E) = (velocity (I := I₁) γ b : E) := by
  have h := mfderiv_comp b (A.contMDiff.mdifferentiable (by simp) (γ b))
    (hc.mdifferentiable (by simp) b)
  have h' : A ∘ γ = γ := funext hh
  rw [h'] at h
  exact congrArg (fun L => L 1) h.symm

omit [ConnectedSpace M] [CompleteSpace E] in
theorem fixed_from_time (hg : RiemannianMetricComplete g)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = g.inner x v w)
    (hc : ContMDiff Iᵣ I₁ ∞ γ) (hgeo : IsGeodesic g γ)
    (hp : A (γ b) = γ b)
    (hv : (mfderiv I₁ I₁ A (γ b) (velocity (I := I₁) γ b) : E) = (velocity (I := I₁) γ b : E))
    (t : ℝ) : A (γ t) = γ t := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₁ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle I₁ M) := inferInstance
  obtain ⟨η,hη,hg',h₀,h₁,he⟩ := fixed_geodesic hg A ha hp (velocity (I := I₁) γ b) hv
  let σ (s : ℝ) := γ (s + b)
  have hs : IsGeodesic g σ := by
    intro s
    simpa only [one_mul] using hasGeodesicEquationAt_comp_affine
      (c := 1) (d := b) (t := s) (hgeo (1*s+b))
  have hshift : HasMFDerivAt Iᵣ Iᵣ (fun s : ℝ => s + b) 0 (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id (0:ℝ)).add_const b)
  have hvel : (mfderiv Iᵣ I₁ σ 0 (1:ℝ) : E) = (velocity (I := I₁) γ b : E) := by
    have h := ((hc.mdifferentiable (by simp) (0+b)).hasMFDerivAt.comp 0 hshift).mfderiv
    have hh : (mfderiv Iᵣ I₁ σ 0 (1:ℝ) : E) = (velocity (I := I₁) γ (0+b) : E) :=
      congrArg (fun L => L 1) h
    exact hh.trans (congrArg (fun t => (velocity (I := I₁) γ t : E)) (zero_add b))
  have heq : η = σ := isGeodesic_eq_of_initial g hg' hs hη.continuous
    (hc.continuous.comp (continuous_id.add continuous_const))
    (h₀.trans (congrArg γ (zero_add b).symm)) (h₁.trans hvel.symm)
  have h := he (t-b)
  rwa [heq,show σ (t-b) = γ t from congrArg γ (sub_add_cancel t b)] at h

end AncientKRF.Soliton
end
