import KRFOrbit.Speed
import KRFRank.WeightFrame
import KRFRank.RigidMaps

/-! # Common periods and nontriviality of the linearization at every fixed point -/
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

open Rectangles
variable [CompactSpace M] [ConnectedSpace M] {p : M}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace I p)} {a b : ℝ}

theorem WeightFrame.trivial_action (hw : WeightFrame g p e a b)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    (t : ℝ) (ha : Real.cos (a*t) = 1 ∧ Real.sin (a*t) = 0)
    (hb : Real.cos (b*t) = 1 ∧ Real.sin (b*t) = 0) :
    (action hk f t : M → M) = id := by
  have hr := Rigid.of_norm (action hk f t).contMDiff (g := g)
    (fun x v => action_isometry hk hs t x v v)
  have hd : mfderiv I I (action hk f t) p = mfderiv I I (@id M) p := by
    rw [mfderiv_id]
    have hh (i : Fin 4) : (mfderiv I I (action hk f t) p (e i) : E) = (e i : E) := by
      rw [(hw.eigen i).linearization hk hs hp]
      split
      · rw [ha.1,ha.2,one_smul,zero_smul,add_zero]
      rw [hb.1,hb.2,one_smul,zero_smul,add_zero]
    apply ContinuousLinearMap.ext
    intro z
    change (mfderiv I I (action hk f t) p z : E) = (z : E)
    conv_lhs => arg 2; rw [← e.sum_repr z]
    simp only [map_sum,map_smul,hh]
    exact e.sum_repr z
  exact funext fun x => rigid_open isOpen_univ isPreconnected_univ (mem_univ p)
    (fun y _ => hr y) (fun y _ => Rigid.refl g y) (action_fixed hk hp t) hd (mem_univ x)

omit [BoundarylessManifold I M] in
theorem constant_of_trivial (hk : IsKahler g J)
    (h : ∀ t, (action hk f t : M → M) = id) : ∀ x y, f x = f y := by
  have hz (x : M) : gradFun g f x = 0 := by
    have he : curveAt (rotation hk f) (rotation_complete hk f) x = fun _ => x :=
      funext fun t => congrFun (h t) x
    have hs := (Orbit.speed (rotation_complete hk f) x).2 0
    rw [he,mfderiv_const] at hs
    have h₁ : J x (gradFun g f x) = 0 := hs.symm
    have h₂ := hk.square x (gradFun g f x)
    rw [h₁,map_zero] at h₂
    exact neg_eq_zero.mp h₂.symm
  refine fun x y => IsLocallyConstant.apply_eq_of_preconnectedSpace (f := (f : M → ℝ))
    (isLocallyConstant_of_mfderiv_eq_zero (f.contMDiff.mdifferentiable (by simp)) ?_) x y
  intro x
  apply ContinuousLinearMap.ext
  intro v
  change mvfderiv (I := I) (f : M → ℝ) x v = 0
  have h₀ : gradientFun g f x = 0 := hz x
  rw [← inner_gradientFun,h₀,map_zero]
  rfl

theorem WeightFrame.nontrivial (hw : WeightFrame g p e a b)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    (hf : ∃ x y, f x ≠ f y) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra! he
  obtain ⟨x,y,hxy⟩ := hf
  exact hxy (constant_of_trivial hk (fun t =>
    hw.trivial_action hk hs hp t (by simp [he.1]) (by simp [he.2])) x y)

end AncientKRF.Soliton
end
