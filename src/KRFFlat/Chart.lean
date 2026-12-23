import DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.Basic
import KRFFields.Local

/-! # Smoothness of the normal coordinates on a small normal neighborhood. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
namespace AncientKRF.Flat
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [I.Boundaryless] in
theorem chart_smooth (e : PartialDiffeomorph I 𝓘(ℝ, E) M E 1) {x : M}
    (hx : x ∈ e.source) (h : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (e x)) :
    ContMDiffAt I 𝓘(ℝ,E) ∞ e x := by
  let c := extChartAt I x
  let F : E → E := (c : M → E) ∘ (e.symm : E → M)
  have hx' : e.symm (e x) = x := e.left_inv hx
  have hc : ContMDiffAt I 𝓘(ℝ,E) ∞ c x := contMDiffAt_extChartAt
  have hd : ContMDiffAt I 𝓘(ℝ,E) ∞ c (e.symm (e x)) := hx'.symm ▸ hc
  have hF : ContDiffAt ℝ ∞ F (e x) :=
    contMDiffAt_iff_contDiffAt.mp (hd.comp (e x) h)
  have hi : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) F (e x)).IsInvertible := by
    unfold F
    rw [mfderiv_comp _ (hd.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp))]
    exact (isInvertible_mfderiv_extChartAt (x := x) (by rw [hx']; exact mem_extChartAt_source x)).comp
      ((e.symm.isLocalDiffeomorphAt _ _ _ (e.map_source hx)).isInvertible_mfderiv one_ne_zero)
  have hi' : (fderiv ℝ F (e x)).IsInvertible := by
    rw [mfderiv_eq_fderiv] at hi
    obtain ⟨a,ha⟩ := hi
    refine ⟨((NormedSpace.fromTangentSpace (e x)).symm.trans a).trans
      (NormedSpace.fromTangentSpace (F (e x))), ?_⟩
    ext v
    exact DFunLike.congr_fun ha v
  obtain ⟨A,hA⟩ := hi'
  have hder : HasFDerivAt F (A : E →L[ℝ] E) (e x) :=
    hA.symm ▸ (hF.differentiableAt (by simp)).hasFDerivAt
  have ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hF.localInverse hder ne
  have hp : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ψ (c x) := by
    have hp' : ContDiffAt ℝ ∞ ψ (F (e x)) := hF.to_localInverse hder ne
    rwa [show F (e x) = c x by simp only [F, Function.comp_apply, hx'],
      ← contMDiffAt_iff_contDiffAt] at hp'
  have inv : ∀ᶠ z in 𝓝 (e x), ψ (F z) = z :=
    (hF.hasStrictFDerivAt hder ne).eventually_left_inverse
  have ce : ContinuousAt e x := e.contMDiffOn_toFun.continuousOn.continuousAt
    (e.open_source.mem_nhds hx)
  apply (hp.comp x hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx, ce.eventually inv] with y hy ih
  change ψ (c (e.symm (e y))) = e y at ih
  rw [show e.symm (e y) = y from e.left_inv hy] at ih
  exact ih.symm

variable [FiniteDimensional ℝ E]
  [T2Space (TangentBundle I M)]
open DifferentialGeometry.Geometry.Exponential

theorem normal_smooth (g : SmoothRiemannianMetric I M) (p : M) {x : M}
    (hx : x ∈ radialTransportSectionDomain g p) :
    ContMDiffAt I 𝓘(ℝ,E) ∞ (normalChartAt g p) x := by
  let e := normalChartAt g p
  have h1 : e x ∈ e.symm.source := e.map_source hx.1
  apply chart_smooth e hx.1
  have hs : ‖e x‖ < GaussLemma.expMapC2Radius g p :=
    hx.2.trans_le (half_le_self (GaussLemma.expMapC2Radius_pos g p).le)
  apply (GaussLemma.expMap_contMDiffAt_infty_of_norm_lt_radius g p hs).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds h1] with v hv
  exact normalChartAt_symm_apply g p hv

end AncientKRF.Flat
