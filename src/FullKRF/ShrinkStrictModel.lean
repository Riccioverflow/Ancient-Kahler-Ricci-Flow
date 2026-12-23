import FullKRF.PicRoundModel
import FullKRF.ShrinkStrict
import FullKRF.ParallelShrink
import FullKRF.EinsteinStatic

/-! # A compact strictly PIC₂ shrinker is round in the given normalization -/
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

open Symmetry Isotropic Isotropic.Deform
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
variable {f : C^∞⟮𝓡 n,M;ℝ⟯} [ConnectedSpace M] [CompactSpace M]

theorem RicciShrinker.einstein_of_parallel (h : RicciShrinker G f)
    (hs : ParallelCurvature G) (x : M) (v w : TangentSpace (𝓡 n) x) :
    ricciTensor G x v w = 1/2 * G.inner x v w := by
  obtain ⟨z,_,hz⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty f.contMDiff.continuous.continuousOn
  have hm : IsLocalMax (⇑f) z := Eventually.of_forall fun y => hz (mem_univ y)
  have hg : gradFun G f z = 0 := gradientFun_eq_zero_of_isLocalMax G hm
    (f.contMDiff.mdifferentiable (by simp) z)
  have ht := h.normalized z
  rw [normGradSqFun_def,hg,map_zero,add_zero] at ht
  have he : (⇑f : M → ℝ) = fun _ => f z := by
    funext y
    refine le_antisymm (hz (mem_univ y)) ?_
    rw [← ht,hs.scalar_constant z y,← h.normalized y]
    exact le_add_of_nonneg_right (normGradSqFun_nonneg _ _ _)
  have hr := h.equation x v w
  rw [he,constant_hess,add_zero] at hr
  exact hr

theorem RicciShrinker.round_model (h : RicciShrinker G f) (hd : 3 ≤ n)
    (hp : StrictPIC2 G) : RoundModel G (1/(2*((n:ℝ)-1))) := by
  let : NeZero n := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  have hc : IsCompact (planes G) := by
    rw [← h.ancient_slice]
    exact planes_compact _ (by norm_num)
  have hpar := (h.centered_iff_parallel hp.weak).mp (lemma_2_3_strict h hp)
  have he := h.einstein_of_parallel hpar
  have hn (y : M) : RealPropagation.RicNonneg G y := (hp.weak y).ricci y
  have ht (y : M) : metricScalarAt G y = (n:ℝ)/2 := by
    obtain ⟨E,_,he',_,_,_⟩ := (hn y).eigenframe
    rw [metricScalarAt_eq_sum_ricciTensor_orthonormal G E he']
    simp [he,he']
    ring
  have h₀ : 3 ≤ (n:ℝ) := by exact_mod_cast hd
  have h₁ : (n:ℝ) ≠ 0 := by linarith
  have h₂ : (n:ℝ)-1 ≠ 0 := by linarith
  have hf : Deform.floor G (1/n) := by
    intro y a
    rw [ht,he]
    exact le_of_eq (by field_simp)
  have hl := (h.inward hp.weak).round_floor (by omega) ht (by linarith) hn
    hf hc (strict_iff.mpr hp)
  rw [show (n:ℝ)/2/n/((n:ℝ)-1) = 1/(2*((n:ℝ)-1)) by field_simp] at hl
  have hb : 0 < 2*((n:ℝ)-1) := by linarith
  refine ⟨by positivity,(div_le_iff₀ hb).mpr (by linarith),?_,ht,he,hl,?_⟩
  · exact one_div_lt_one_div_of_lt hb (by linarith)
  exact fun y => hl.operator hf (hn y) (by rw [ht]; field_simp)

end Paper
end AncientKRF
end
