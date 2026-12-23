import KRFRank.RadialJet
import KRFRank.InvariantGradient
import KRFRank.SolitonWeights

/-! # A half-turn connects the two ends of a downhill eigendirection -/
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
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}

def signed (σ : ℝ) (f : C^∞⟮I₁,M;ℝ⟯) : C^∞⟮I₁,M;ℝ⟯ :=
  ⟨fun x => σ * f x,contMDiff_const.mul f.contMDiff⟩

omit [T2Space M] [CompleteSpace E] in
theorem signed_grad (g : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (σ : ℝ) (p : M) :
    gradFun g (signed σ f) p = σ • gradFun g f p :=
  gradientFun_smul g σ f p

omit [T2Space M] [CompleteSpace E] in
theorem signed_hess (g : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (σ : ℝ) (p : M)
    (v w : TangentSpace I₁ p) : hessFun g (signed σ f) p v w = σ * hessFun g f p v w := by
  change hessFun g (σ • (f : M → ℝ)) p v w = _
  rw [hessFun_smul]
  rfl

variable [CompactSpace M]

theorem RadialChart.half_turn (he : RadialChart g p e)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {v : E} (hv : Weight g p v a) (ha : a ≠ 0) (b : ℝ) :
    action hk f (Real.pi/a) (e (b • v)) = e (b • (-v)) := by
  rw [he.equivariant _ (action_isometry hk hs _) (action_fixed hk hp _),map_smul,
    hv.linearization hk hs hp,mul_div_cancel₀ _ ha,Real.cos_pi,Real.sin_pi,
    neg_one_smul,zero_smul,add_zero]

theorem RadialChart.downhill (he : RadialChart g p e)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {v : E} (hv : Weight g p v a) (hu : g.inner p v v = 1) (hn : σ*a < 0) :
    DescendingAt (signed σ f : M → ℝ) p := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let F := signed σ f
  have hh : hessFun g f p v v = a := by
    have h := hs p v v
    rw [← inner_ricciSharp,hv,map_smul,smul_apply,smul_eq_mul,hu] at h
    linarith only [h]
  refine paired_descent (e := e) (v := v) F.contMDiff.continuous he.center he.images
    (he.smooth.mono fun _ h => h.continuousAt) (he.smooth_two F) ?_ ?_ ?_
  · rwa [he.second,signed_hess,hh]
  · rw [he.first,signed_grad,hp,smul_zero,map_zero,zero_apply]
  intro b _
  let x := e (b • v)
  let γ (t : ℝ) := action hk f t x
  have hc : Continuous γ := (Orbit.speed (rotation_complete hk f) x).1.continuous
  refine ⟨range γ,isPreconnected_range hc,⟨0,curveAt_zero _ (rotation_complete hk f) x⟩,
    ⟨Real.pi/a,he.half_turn hk hs hp hv (right_ne_zero_of_mul hn.ne) b⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  exact congrArg (σ * ·) (action_potential hk f t x)

end AncientKRF.Soliton
end
