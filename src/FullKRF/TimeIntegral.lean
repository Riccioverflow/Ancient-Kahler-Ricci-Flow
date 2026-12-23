import FullKRF.TimeFields
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Parameter differentiation on a compact manifold -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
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
namespace FormPower

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}
omit [SigmaCompactSpace M]
attribute [local instance] localTwo localOne
variable {w : ∀ z, TangentSpace (𝓡 d) (f z)} {x : M}
open Function

open DifferentialGeometry.Geometry.VectorField
variable {A : ℝ × M → N}


open MeasureTheory

variable {P : ℝ × M → ℝ}
omit [T2Space M]

theorem real_time_deriv (h : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞ P) (t : ℝ) (x : M) :
    HasDerivAt (fun s => P (s,x)) (mvfderiv ((𝓘(ℝ)).prod (𝓡 n)) P (t,x) (timeAxis n M (t,x))) t := by
  have hi : ContMDiff 𝓘(ℝ) ((𝓘(ℝ)).prod (𝓡 n)) ∞ (fun r : ℝ => (r,x)) := contMDiff_id.prodMk contMDiff_const
  have hd := mvfderiv_comp_apply t (h.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) _)
    (show TangentSpace 𝓘(ℝ) t from (1 : ℝ))
  rw [mfderiv_prod_left,mvfderiv_eq_fderiv] at hd
  have he : deriv (fun s => P (s,x)) t = mvfderiv ((𝓘(ℝ)).prod (𝓡 n)) P (t,x) (timeAxis n M (t,x)) := hd
  rw [← he]
  exact ((contMDiff_iff_contDiff.mp (h.comp hi)).differentiable (by simp) t).hasDerivAt

theorem time_integral [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (h : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞ P) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, P (s,x) ∂μ)
      (∫ x, mvfderiv ((𝓘(ℝ)).prod (𝓡 n)) P (t,x) (timeAxis n M (t,x)) ∂μ) t := by
  let D := fun q : ℝ × M => mvfderiv ((𝓘(ℝ)).prod (𝓡 n)) P q (timeAxis n M q)
  have hc : Continuous D := (h.mvfderiv (timeAxis n M).contMDiff (by simp)).continuous
  have hi (s : ℝ) : Continuous (fun x => P (s,x)) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  have hb := (isCompact_Icc (a := t-1) (b := t+1)).prod (isCompact_univ (X := M))
  obtain ⟨C,hC⟩ := hb.exists_bound_of_continuousOn hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => P (s,x)) (F' := fun s x => D (s,x)) (bound := fun _ => C)
    (μ := μ) (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith))
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable)
    ((hi t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all μ fun x s hs => hC (s,x) ⟨hs,mem_univ x⟩)
    (integrable_const C)
    (ae_of_all μ fun x s _ => real_time_deriv h s x)).2

end FormPower

end Paper
end AncientKRF
end
