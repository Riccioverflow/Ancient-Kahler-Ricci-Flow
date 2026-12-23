import FullKRF.FluxField
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.BracketDivergenceForm
import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace

/-! # The divergence identity for a moving pullback of a Kähler form power -/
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


open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator

theorem div_frame (k : IsKahler G J) (hd : 2*l = n) (h : IsKahler H K)
    (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) (hw : Along (n := d) (𝓡 n) f w)
    (U : Slot l → SmoothField (𝓡 n) M) (hv : volumeFrame G J U x = 1)
    (hU : ∀ i, leviCivitaConnection G (U i) x = 0) :
    Local.Formula.divergenceG G (fluxField k hd h hf hw) x =
      ∑ i, mvfderiv (𝓡 n) (coefficient U H K f w i) x (U i x) := by
  have he : sectionSmul (volumeFrame G J U) (volumeFrame_smooth k U) (fluxField k hd h hf hw) =
      ∑ i, sectionSmul (coefficient U H K f w i) (coefficient_smooth U h hf hw i) (U i) := by
    apply ContMDiffSection.ext
    intro z
    rw [ContMDiffSection.finset_sum_apply]
    exact current_frame k hd H K f w U z
  have hz (i) : Local.Formula.divergenceG G (U i) x = 0 := by
    rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint G (U i)
      (BoundarylessManifold.isInteriorPoint : x ∈ (𝓡 n).interior M),divergence,hU]
    exact map_zero _
  have hs := congrArg (fun V => Local.Formula.divergenceG G V x) he
  rw [Global.divergence_g_smoothSmul,hv,one_mul,divergence_g_finset_sum] at hs
  have ht : DirectionalDerivative.tangentSectionAction (fluxField k hd h hf hw)
      (volumeFrame G J U) x = 0 := volumeFrame_stationary k U hU _
  rw [ht,add_zero] at hs
  refine hs.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [Global.divergence_g_smoothSmul,hz,mul_zero,zero_add]
  rfl

theorem div_variation (k : IsKahler G J) (hd : 2*l = n) (h : IsKahler H K)
    (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) (hw : Along (n := d) (𝓡 n) f w)
    (U : Slot l → SmoothField (𝓡 n) M) (hv : volumeFrame G J U x = 1)
    (hU : ∀ i, leviCivitaConnection G (U i) x = 0) :
    Local.Formula.divergenceG G (fluxField k hd h hf hw) x =
      variation (power (form H K (f x)) l) (fun i => push (n := d) (𝓡 n) f (U i) x)
        (fun i => alongD H (𝓡 n) f w x (U i x)) := by
  rw [div_frame k hd h hf hw U hv hU]
  simp only [deriv_coefficient U h hf hw]
  apply variation_sum _ _ _ _ (fun i j =>
    alongD H (𝓡 n) f (push (n := d) (𝓡 n) f (U j)) x (U i x))
  intro i j
  apply push_symm G H hf (U j) (U i)
  rw [hU,hU]
  rfl

end FormPower

end Paper
end AncientKRF
end
