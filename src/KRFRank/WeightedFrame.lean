import KRFRank.NullMinor
import KRFRank.PairValues

/-! # Allowing a vanishing vector in a test on two orthogonal complex lines -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}

variable {a b : ℝ}


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem weighted_frame (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (hw : 0 < weight g x u v)
    (ho : g.inner x u v = 0) (hi : g.inner x u (J x v) = 0) :
    ∃ y z : TangentSpace I x, Adapted g J x ![y,J x y,z,J x z] ∧
      ∃ a b : ℝ, a • y = u ∧ b • z = v := by
  by_cases hu : u = 0
  · have hv := (weight_pos_iff.mp hw).resolve_left (not_not.mpr hu)
    obtain ⟨b,hb,he⟩ := unit_scale hv g
    obtain ⟨y,hy⟩ := extend_unit hk hd he
    have h₁ : g.inner x y y = 1 := hy.orth 2 2
    have h₂ : g.inner x y (b • v) = 0 := hy.orth 2 0
    have h₃ : g.inner x y (J x (b • v)) = 0 := hy.orth 2 1
    exact ⟨_,_,adapted hk h₁ he h₂ h₃,0,b⁻¹,(zero_smul ℝ _).trans hu.symm,
      inv_smul_smul₀ hb.ne' _⟩
  obtain ⟨a,ha,he⟩ := unit_scale hu g
  by_cases hv : v = 0
  · obtain ⟨z,hz⟩ := extend_unit hk hd he
    exact ⟨_,_,hz,a⁻¹,0,inv_smul_smul₀ ha.ne' _,(zero_smul ℝ _).trans hv.symm⟩
  obtain ⟨b,hb,hf⟩ := unit_scale hv g
  exact ⟨_,_,adapted hk he hf (by simp [ho]) (by simp [hi]),a⁻¹,b⁻¹,
    inv_smul_smul₀ ha.ne' _,inv_smul_smul₀ hb.ne' _⟩

theorem real_of_null (hk : IsKahler g J)
    (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z)
    (hz : bisec (paperRm g x) (J x) u v = 0) :
    Sphere.Ray.RealNull (paperRm g x) (J x) u v := by
  have h := hk.identities x
  have hs := h.section_of_difference hp
  have hm := h.pencil_minor (paperRm_smul g x) hs u v
  rw [h.b_sectional] at hz
  have hn := hs u v
  have hi := hs u (J x v)
  have h₁ : paperRm g x u v u v = 0 := by linarith only [hz,hn,hi]
  unfold minor at hm
  rw [h₁,zero_mul] at hm
  refine ⟨(h.b_sectional u v).trans hz,h₁,?_⟩
  nlinarith only [hm]

end AncientKRF.TwoPlanes
end
