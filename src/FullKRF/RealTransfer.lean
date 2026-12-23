import FullKRF.RealSimply
import DifferentialGeometry.Geometry.Curvature.RicciPullback

/-! # Transport of symmetry and Einstein normalization under a diffeomorphism -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
variable {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N] [T2Space N]
omit [SigmaCompactSpace M] in
theorem GlobalSymmetry.pull (hs : GlobalSymmetry G) (e : N ≃ₘ⟮𝓡 k,𝓡 n⟯ M) :
    GlobalSymmetry (pullbackMetricCross G e) := by
  intro x
  obtain ⟨s,hx,hi,hn,hm⟩ := hs (e x)
  let q := e.trans (s.trans e.symm)
  refine ⟨q,?_,?_,?_,?_⟩
  · change e.symm (s (e x)) = x
    rw [hx,e.symm_apply_apply]
  · intro z
    change e.symm (s (e (e.symm (s (e z))))) = z
    rw [e.apply_symm_apply,hi,e.symm_apply_apply]
  · intro v
    change mfderiv (𝓡 k) (𝓡 k) ((e.symm ∘ s) ∘ e) x v = -v
    have h₁ := e.contMDiff.mdifferentiableAt (by simp) (x := x)
    have h₂ := s.contMDiff.mdifferentiableAt (by simp) (x := e x)
    have h₃ := e.symm.contMDiff.mdifferentiableAt (by simp) (x := s (e x))
    rw [mfderiv_comp_apply x (h₃.comp (e x) h₂) h₁,
      mfderiv_comp_apply (e x) h₃ h₂,hn]
    have hu (y : M) (w : EuclideanSpace ℝ (Fin n)) :
        (mfderiv (𝓡 n) (𝓡 k) e.symm y (-w) : EuclideanSpace ℝ (Fin k)) =
          -mfderiv (𝓡 n) (𝓡 k) e.symm y w := map_neg _ _
    change (mfderiv (𝓡 n) (𝓡 k) e.symm (s (e x))
      (-mfderiv (𝓡 k) (𝓡 n) e x v) : EuclideanSpace ℝ (Fin k)) = -v
    rw [hu,hx]
    have he : (⇑e.symm ∘ e : N → N) = id := funext (fun y => e.symm_apply_apply y)
    have hd := mfderiv_comp_apply x
      (e.symm.contMDiff.mdifferentiableAt (by simp) (x := e x)) h₁ v
    rw [he,mfderiv_id] at hd
    exact congrArg Neg.neg hd.symm
  · unfold q
    rw [← pullbackMetricCross_trans,← pullbackMetricCross_trans,pullbackMetricCross_trans G,
      Diffeomorph.symm_trans_self,pullbackMetricCross_refl,hm]

omit [SigmaCompactSpace M] in
theorem RealPresentation.compact_factor [SimplyConnectedSpace M] [CompactSpace M]
    (P : RealPresentation G) :
    GlobalSymmetry G ∧ ∀ x (v w : TangentSpace (𝓡 n) x),
      ricciTensor G x v w = 1/2 * G.inner x v w := by
  obtain ⟨_,e,he⟩ := P.compact_iso
  have hi : pullbackMetricCross P.N.g e.symm = G := by
    rw [← he,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,pullbackMetricCross_refl]
  rw [← hi]
  refine ⟨P.N.symm.pull e.symm,?_⟩
  intro x v w
  rw [ricciTensor_pullbackMetricCross,pullbackMetricCross_inner,P.N.einstein]

end Paper
end AncientKRF
end
