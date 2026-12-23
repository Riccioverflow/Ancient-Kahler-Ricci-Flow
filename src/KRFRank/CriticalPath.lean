import KRFRank.WeightAction
import KRFOrbit.Ray

/-! # Fixed points of the Hamiltonian action and critical paths -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.ODE

namespace AncientKRF.Soliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {f : C^∞⟮I,M;ℝ⟯}

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable [CompactSpace M] {p : M}

omit [BoundarylessManifold I M] in
theorem critical_iff_fixed (hk : IsKahler g J) :
    gradFun g f p = 0 ↔ ∀ t, action hk f t p = p := by
  refine ⟨fun h => action_fixed hk h,fun h => ?_⟩
  have he : curveAt (rotation hk f) (rotation_complete hk f) p = fun _ => p := funext h
  have hs := (Orbit.speed (rotation_complete hk f) p).2 0
  rw [he,mfderiv_const] at hs
  have h₁ : J p (gradFun g f p) = 0 := hs.symm
  have h₂ := hk.square p (gradFun g f p)
  rw [h₁,map_zero] at h₂
  exact neg_eq_zero.mp h₂.symm

omit [CompleteSpace E] [BoundarylessManifold I M] [CompactSpace M] [T2Space M] [I.Boundaryless] in
theorem critical_path {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hz : ∀ t, gradFun g f (γ t) = 0) (s t : ℝ) : f (γ s) = f (γ t) := by
  have hd := f.contMDiff.mdifferentiable (by simp)
  have he := hγ.mdifferentiable (by simp)
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := (f : M → ℝ) ∘ γ)
    (isLocallyConstant_of_mfderiv_eq_zero (hd.comp he) ?_) s t
  intro r
  apply ContinuousLinearMap.ext
  intro v
  rw [mfderiv_comp r (hd _) (he _)]
  change mvfderiv (I := I) (f : M → ℝ) (γ r) (mfderiv 𝓘(ℝ,ℝ) I γ r v) = 0
  have h₀ : gradientFun g f (γ r) = 0 := hz r
  rw [← inner_gradientFun,h₀,map_zero]
  rfl

end AncientKRF.Soliton
end
