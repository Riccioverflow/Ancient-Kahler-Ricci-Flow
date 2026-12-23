import FullKRF.ShrinkFinite
import FullKRF.RealModuli
import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianRigidity

/-! # The Gaussian branch of Lemma 2.3 in every dimension -/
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
variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

/-- The origin of the Gaussian is selected by the minimum of the potential.
Normalization removes any additive constant. -/
theorem RicciShrinker.gaussian (h : RicciShrinker G f)
    {x : M} (hx : metricScalarAt G x = 0) :
    ∃ e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ EuclideanSpace ℝ (Fin n),
      pullbackMetricCross euclideanMetric e = G ∧ ∀ y, f y = ‖e y‖ ^ 2 / 4 := by
  by_cases hn : n = 0
  · subst n
    let : Subsingleton M := singleton_of_dim_zero rfl
    let e : M ≃ₘ⟮𝓡 0,𝓡 0⟯ EuclideanSpace ℝ (Fin 0) :=
      { toFun := fun _ => 0, invFun := fun _ => x
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        contMDiff_toFun := contMDiff_const
        contMDiff_invFun := contMDiff_const }
    refine ⟨e,?_,?_⟩
    · apply SmoothRiemannianMetric.ext_inner
      intro y v w
      have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
      rw [hv]
      simp
    · intro y
      have hm : IsLocalMin (⇑f) x :=
        Eventually.of_forall fun z => le_of_eq (congrArg (⇑f) (Subsingleton.elim x z))
      have he := normalizedGradientRicciSoliton_potential_eq_scalar_of_isLocalMin h.dg hm
      rw [Subsingleton.elim y x,he,hx,show e x = 0 from rfl,norm_zero]
      norm_num
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  obtain ⟨_,e,b,he,hb⟩ := normalizedGradientRicciSoliton_isGaussian_of_scalar_eq_zero h.dg hx
  rw [scaleMetric_one_eq] at he
  have hf (y : M) : f y + b = ‖e y‖ ^ 2 / 4 :=
    congrArg (fun u : C^∞⟮𝓡 n,M;ℝ⟯ => u y) hb
  obtain ⟨y,hy⟩ := e.surjective 0
  change e y = 0 at hy
  have hz := hf y
  rw [hy,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at hz
  have hm : IsLocalMin (⇑f) y := by
    apply Eventually.of_forall
    intro z
    change f y ≤ f z
    linarith only [hz,hf z,sq_nonneg ‖e z‖]
  have hmin := normalizedGradientRicciSoliton_potential_eq_scalar_of_isLocalMin h.dg hm
  rw [← he,metricScalar_cross,euclideanMetric_scalarCurvature] at hmin
  have hzero : b = 0 := by linarith only [hmin,hz]
  exact ⟨e,he,fun z => by simpa only [hzero,add_zero] using hf z⟩

end Paper
end AncientKRF
end
