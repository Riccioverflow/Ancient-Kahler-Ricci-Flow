import KRFRank.SolitonKilling

/-! # Linearization of the isometric action on a Ricci eigenline -/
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

variable {p : M} {v : TangentSpace I p} {a : ℝ}

/-- The real weight of the rotation on an eigenspace of the Hessian. -/
def Weight (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) (a : ℝ) : Prop :=
  ricciSharp g p v = (1/2 - a) • v

theorem Weight.rotate (hv : Weight g p v a) (hk : IsKahler g J) :
    Weight g p (J p v) a := by
  unfold Weight at *
  rw [Harnack.Steady.commute hk,hv,map_smul]

omit [CompleteSpace E] in
theorem Weight.angular (hv : Weight g p v a) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) :
    leviCivitaConnection g (rotation hk f) p v = a • J p v := by
  rw [rotation_cov hk hs,hv,map_smul,sub_smul]
  abel

variable [CompactSpace M]

theorem Weight.linearization (hv : Weight g p v a) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0) (t : ℝ) :
    (mfderiv I I (action hk f t) p v : E) =
      Real.cos (a*t) • (v : E) + Real.sin (a*t) • (J p v : E) := by
  have hz : rotation hk f p = 0 := show J p (gradFun g f p) = 0 by rw [hp,map_zero]
  let A : E →L[ℝ] E := leviCivitaConnection g (rotation hk f) p
  let Z (r : ℝ) : E := mfderiv I I (action hk f r) p v
  have h₀ : Z 0 = v := by
    have hi : (action hk f 0 : M → M) = id := funext (curveAt_zero _ (rotation_complete hk f))
    unfold Z
    rw [hi,mfderiv_id]
    rfl
  have h₁ : A v = -(-a) • (J p v : E) := by
    rw [neg_neg]
    exact hv.angular hk hs
  have h₂ : A (J p v) = (-a) • (v : E) := by
    have h := (hv.rotate hk).angular hk hs
    rw [hk.square,smul_neg,← neg_smul] at h
    exact h
  have e := Orbit.rotate A v (J p v) (-a) h₁ h₂ Z h₀
    (Orbit.linearization g (rotation_complete hk f) hz v) t
  rw [neg_mul,Real.cos_neg,Real.sin_neg,neg_smul,sub_neg_eq_add] at e
  exact e

theorem Weight.period (hv : Weight g p v a) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0) (ha : a ≠ 0) :
    (mfderiv I I (action hk f (2*Real.pi/a)) p v : E) = (v : E) := by
  rw [hv.linearization hk hs hp,mul_div_cancel₀ _ ha,Real.cos_two_pi,Real.sin_two_pi,
    one_smul,zero_smul,add_zero]

end AncientKRF.Soliton
end
