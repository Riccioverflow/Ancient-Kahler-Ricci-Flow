import KRFRank.CriticalPath

/-! # The isometric action preserves the soliton potential and its gradient -/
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
theorem action_potential (hk : IsKahler g J) (f : C^∞⟮I,M;ℝ⟯) (t : ℝ) (x : M) :
    f (action hk f t x) = f x := by
  let γ := curveAt (rotation hk f) (rotation_complete hk f) x
  have h := Orbit.speed (rotation_complete hk f) x
  have hd := f.contMDiff.mdifferentiable (by simp)
  have he := h.1.mdifferentiable (by simp)
  have hz (s : ℝ) : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ((f : M → ℝ) ∘ γ) s = 0 := by
    rw [mfderiv_comp s (hd _) (he _)]
    have hv : mvfderiv (I := I) (f : M → ℝ) (γ s) (mfderiv 𝓘(ℝ,ℝ) I γ s 1) = 0 := by
      rw [← inner_gradientFun,h.2 s]
      let v := gradFun g f (γ s)
      change g.inner (γ s) v (J (γ s) v) = 0
      linarith only [Harnack.kahler_skew hk (γ s) v v,g.symm (γ s) v (J (γ s) v)]
    apply ContinuousLinearMap.ext
    intro r
    let a : ℝ := r
    have hr : r = a • (1 : TangentSpace 𝓘(ℝ,ℝ) s) := (mul_one a).symm
    change mvfderiv (I := I) (f : M → ℝ) (γ s) (mfderiv 𝓘(ℝ,ℝ) I γ s r) = 0
    rw [hr,map_smul,map_smul,hv,smul_zero]
  have hx := IsLocallyConstant.apply_eq_of_preconnectedSpace (f := (f : M → ℝ) ∘ γ)
    (isLocallyConstant_of_mfderiv_eq_zero (hd.comp he) hz) t 0
  exact hx.trans (congrArg f (curveAt_zero _ (rotation_complete hk f) x))

theorem action_grad (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (t : ℝ) (x : M) :
    mfderiv I I (action hk f t) x (gradFun g f x) = gradFun g f (action hk f t x) := by
  let A := action hk f t
  have he : (f : M → ℝ) ∘ A = f := funext (action_potential hk f t)
  have hd := mfderiv_comp x (f.contMDiff.mdifferentiable (by simp) (A x))
    (A.contMDiff.mdifferentiable (by simp) x)
  rw [he] at hd
  apply inner_ext_at g (A x)
  intro w
  obtain ⟨v,rfl⟩ := (A.mfderivToContinuousLinearEquiv (by decide) x).surjective w
  have h (y : M) (v : TangentSpace I y) : g.inner y (gradFun g f y) v =
      mvfderiv (I := I) (f : M → ℝ) y v := inner_gradientFun g _ _ _
  refine (action_isometry hk hs t x (gradFun g f x) v).trans ?_
  rw [h,h]
  exact congrArg (fun L => L v) hd

end AncientKRF.Soliton
end
