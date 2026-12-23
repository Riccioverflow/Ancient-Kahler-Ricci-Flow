import KRFRank.SolitonIncrease
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import KRFExperiment.Rescale

/-! # Normalizing a compact positively curved soliton obstruction -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



structure Soliton.StrictShrinker (g : SmoothRiemannianMetric (𝓡 n) M)
    (J : TangentJ (𝓡 n) M) (f : C^∞⟮𝓡 n,M;ℝ⟯) : Prop where
  kahler : IsKahler g J
  positive : StrictBK g J
  soliton : gradientRicciSoliton g f 1
  normalized : hamiltonNormalized g f 1

omit [ConnectedSpace M] [SigmaCompactSpace M] in
theorem TwoPlanes.StrictBK.scale {σ : ℝ} (h : StrictBK G J) (hσ : 0 < σ) :
    StrictBK (scaleMetric σ hσ G) J := by
  intro x u v hu hv
  have hp := h x u v hu hv
  unfold bisec paperRm at hp ⊢
  rw [eq_inner_riem] at hp
  rw [eq_inner_riem,scaleMetric_inner,← mul_neg]
  simp only [lcConn_scaleMetric]
  exact mul_pos hσ hp

theorem CompactFailure.strict_shrinker (h : CompactFailure.{u} n) :
    ∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a), 6 ≤ d ∧ d ≤ n ∧ Even d ∧
      CompactSpace B.N ∧ ∃ (g : SmoothRiemannianMetric (𝓡 d) B.N) (f : C^∞⟮𝓡 d,B.N;ℝ⟯),
        Soliton.StrictShrinker g B.complex f ∧
        (∃ x y, metricScalarAt g x ≠ metricScalarAt g y) ∧ ∃ x y, f x ≠ f y := by
  obtain ⟨d,a,B,h6,hd,he,hc,_,_,_,t,ht,σ,hσ,f,hg,hn,⟨x,y,hr⟩,hf,_,hp⟩ := h.minimal_positive
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have ha := normalizedGradientRicciSoliton_scaleMetric_of_hamiltonNormalized
    (B.flow.complete t ht.le) hg hn hσ
  refine ⟨d,a,B,h6,hd,he,hc,_,f,⟨(B.solution.kahler t ht.le).scale hσ,
    hp.scale hσ,ha.2.1,fun z => ?_⟩,⟨x,y,?_⟩,hf⟩
  · rw [one_mul]
    exact ha.2.2 z
  rw [scalar_scale,scalar_scale]
  exact fun hxy => hr (mul_left_cancel₀ (inv_ne_zero hσ.ne') hxy)

end AncientKRF
end
