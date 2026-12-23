import FullKRF.SolitonAverage
import FullKRF.RealFlowCover

/-! # Descending a gradient soliton through any finite Riemannian quotient -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF
namespace Paper
namespace Potential
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] {g : SmoothRiemannianMetric I X} {c : ℝ}

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {U : Type*} [TopologicalSpace U] {J : ModelWithCorners ℝ D U} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace U Y] [IsManifold J ∞ Y]
  [T2Space Y] {k : SmoothRiemannianMetric J Y}
  {Γ : Type*} [Group Γ] [MulAction Γ X] {P : X → Y}

omit [I.Boundaryless] [J.Boundaryless] [T2Space X] [T2Space Y]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [IsManifold I ∞ X] [IsManifold J ∞ Y] in
theorem descend_function (f : C^∞⟮I,X;ℝ⟯)
    (hd : IsLocalDiffeomorph I J ∞ P) (hs : Function.Surjective P)
    (hq : IsQuotientCoveringMap P Γ) (hi : ∀ a : Γ, ∀ x : X, f (a • x) = f x) :
    ∃ u : C^∞⟮J,Y;ℝ⟯, ∀ x, f x = u (P x) := by
  choose r hr using fun y => hs y
  have he (x : X) : f x = f (r (P x)) := by
    obtain ⟨a,ha⟩ := hq.apply_eq_iff_mem_orbit.mp (hr (P x))
    change a • x = r (P x) at ha
    rw [← ha,hi]
  have hu : ContMDiff J 𝓘(ℝ,ℝ) ∞ (f ∘ r) := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    have hl := hd x
    have hh := hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
    have ht := f.contMDiff.contMDiffAt.comp (P x) (hl.contMDiffOn_localInverse.contMDiffAt hh)
    apply ht.congr_of_eventuallyEq
    filter_upwards [hh] with z hz
    change f (r z) = f (hl.localInverse z)
    have h := he (hl.localInverse z)
    rw [hl.localInverse_right_inv hz] at h
    exact h.symm
  exact ⟨⟨_,hu⟩,he⟩

variable [SigmaCompactSpace X] [SigmaCompactSpace Y] [Finite Γ]

theorem descend (f : C^∞⟮I,X;ℝ⟯) (hf : gradientRicciSoliton g f c)
    (hd : IsLocalDiffeomorph I J ∞ P) (hs : Function.Surjective P)
    (hp : localPullMetric k P hd = g) (hq : IsQuotientCoveringMap P Γ)
    (e : Γ → X ≃ₘ⟮I,I⟯ X) (he : ∀ a x, e a x = a • x)
    (hi : ∀ a, pullbackMetricCross g (e a) = g) :
    ∃ u : C^∞⟮J,Y;ℝ⟯, gradientRicciSoliton k u c := by
  classical
  let := Fintype.ofFinite Γ
  let F : Γ → C^∞⟮I,X;ℝ⟯ := fun a => f.comp (e a).toContMDiffMap
  have hF (a : Γ) : gradientRicciSoliton g (F a) c := by
    have h := gradientRicciSoliton_pullbackCross hf (e a)
    rw [hi] at h
    exact h
  have hm (a : Γ) (x : X) : mean F (a • x) = mean F x := by
    have hs' (z : X) : (∑ b, F b : C^∞⟮I,X;ℝ⟯) z = ∑ b, F b z :=
      map_sum (ContMDiffMap.evalRingHom z : C^∞⟮I,X;ℝ⟯ →+* ℝ) F Finset.univ
    change (Fintype.card Γ : ℝ)⁻¹ * (∑ b, F b : C^∞⟮I,X;ℝ⟯) (a • x) =
      (Fintype.card Γ : ℝ)⁻¹ * (∑ b, F b : C^∞⟮I,X;ℝ⟯) x
    rw [hs',hs']
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight a)
    intro b
    change f (e b (a • x)) = f (e (b*a) x)
    rw [he,he,mul_smul]
  obtain ⟨u,hu⟩ := descend_function (mean F) hd hs hq hm
  exact ⟨u,gradientRicciSoliton_of_surjective_localPullMetric (average F hF) hd hs hp hu⟩

end Potential

end Paper
end AncientKRF
end
