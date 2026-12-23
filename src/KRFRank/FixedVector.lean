import KRFRank.WeightAction

/-! # Tangent vectors fixed by every time of the action -/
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

theorem fixed_vector_iff (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (v : TangentSpace I p) :
    (∀ t, (mfderiv I I (action hk f t) p v : E) = (v : E)) ↔ Weight g p v 0 := by
  constructor
  · intro h
    have hz : rotation hk f p = 0 := show J p (gradFun g f p) = 0 by rw [hp,map_zero]
    have hd : HasDerivAt (fun t => (mfderiv I I (action hk f t) p v : E))
        (leviCivitaConnection g (rotation hk f) p v : E) 0 := by
      have h₀ := Orbit.linearization g (rotation_complete hk f) hz v 0
      change HasDerivAt (fun t => (mfderiv I I (action hk f t) p v : E))
        (leviCivitaConnection g (rotation hk f) p (mfderiv I I (action hk f 0) p v : E) : E) 0
        at h₀
      rw [h 0] at h₀
      exact h₀
    rw [funext h] at hd
    have he : leviCivitaConnection g (rotation hk f) p v = 0 :=
      hd.unique (hasDerivAt_const (0 : ℝ) (v : E))
    rw [rotation_cov hk hs] at he
    have he' := congrArg (J p) (sub_eq_zero.mp he)
    rw [map_smul,hk.square,hk.square,smul_neg,neg_inj] at he'
    exact (show ricciSharp g p v = (1/2 - (0:ℝ)) • v by rw [sub_zero,he'])
  intro hv t
  rw [hv.linearization hk hs hp,zero_mul,Real.cos_zero,Real.sin_zero,
    one_smul,zero_smul,add_zero]

end AncientKRF.Soliton
end
