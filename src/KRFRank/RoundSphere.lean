import KRFRank.StereoImmersion
import KRFRank.HolomorphicMotion

/-! # An immersed holomorphic sphere from one maximal line in parallel curvature -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.TwoPlanes
open Soliton Sphere.Dolbeault

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] {J : TangentJ 𝓘(ℝ,E) M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,ℂ)
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {k : ℝ} {P : M → E → M}
  {x : M} {u : TangentSpace 𝓘(ℝ,E) x}


theorem RoundMaximum.chart (h : RoundMaximum (I := I₁) g J k) (he : CompleteExp (I := I₁) g P)
    (hu : MaxLine (I := I₁) (x := x) g J u (k^2)) : ImmersedChart J (sphereChart (I := I₁) P J k x u) := by
  let a := sphereChart (I := I₁) P J k x u
  let D (z : ℂ) : ℂ →L[ℝ] E := mfderiv I₂ I₁ a z
  have ha := he.sphereChart_regular J k x u
  have hd (z : ℂ) : (∀ w, D z (Complex.I * w) = complexAxis (I := I₁) J (a z) (D z w)) ∧
      Function.Injective (D z) := by
    by_cases hz : z = 0
    · subst z
      exact hu.at_origin h.positive he
    exact (h.fan he hu).stereographic ha (fun θ _ hr => sphereChart_polar (I := I₁) P J k x u θ hr) hz
  exact ⟨ha,fun z => (hd z).1,fun z => (hd z).2⟩

theorem RoundMaximum.immersed [T2Space (TangentBundle I₁ M)] (h : RoundMaximum (I := I₁) g J k)
    (he : CompleteExp (I := I₁) g P) (hu : MaxLine (I := I₁) (x := x) g J u (k^2)) : ImmersedSphere J := by
  have hf := h.fan he hu
  refine ⟨_,_,h.chart he hu,h.chart he hf.opposite_line,fun z hz => ?_⟩
  exact hf.transition he (a := sphereChart (I := I₁) P J k x u)
    (fun θ _ hr => sphereChart_polar (I := I₁) P J k x u θ hr) hz

end AncientKRF.TwoPlanes
end
