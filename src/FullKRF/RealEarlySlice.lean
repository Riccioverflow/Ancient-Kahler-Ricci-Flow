import FullKRF.ShrinkObstructionRicci
import FullKRF.PicRoundSlice
import FullKRF.NegativeTime

/-! # Reduction of the early Kähler and Einstein cases to previously established classifications -/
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

open Symmetry Isotropic.Deform
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

namespace RealLeaf.Obstruction
variable {P : RealLeaf.{u} n} (h : P.Obstruction)
include h

theorem no_early_complex (hb : b < 0) (J : TangentJ (𝓡 n) P.X)
    (hk : ∀ s < b, IsKahler (P.flow.S.metric s) J) : False := by
  have ha : b - 1 < b := by linarith
  have ht := ha.trans hb
  obtain ⟨κ,hκ⟩ := h.nc
  obtain ⟨C,hC,hbd⟩ := typeI_uniform P.typeI
  have hh : RealKappa (earlier P.flow ht) κ := by
    refine ⟨fun s hs => P.pic _ (add_nonpos ht.le hs),
      ⟨C,hC,fun s hs => hbd _ (add_nonpos ht.le hs)⟩,
      fun s hs => hκ _ (add_nonpos ht.le hs)⟩
  have hj : (earlier P.flow ht).Kahler J :=
    fun s hs => hk (b-1+s) (lt_of_le_of_lt (add_le_of_nonpos_right hs) ha)
  have he := hh.flow_iff_parallel.mp ⟨(theorem_1_2_kahler hh hj).choose⟩
  change ParallelCurvature (P.flow.S.metric (b-1+0)) at he
  rw [add_zero] at he
  exact h.no_parallel ht.le he

theorem shrink_of_einstein (ht : t < 0) {c : ℝ}
    (he : ∀ x (v w : TangentSpace (𝓡 n) x),
      ricciTensor (P.flow.S.metric t) x v w = c * (P.flow.S.metric t).inner x v w) :
    ∃ d ≤ n, ∃ A : CompactShrink.{u} d, A.Obstruction := by
  let : CompactSpace P.X := h.compact
  have hd := h.dim
  let : NeZero n := ⟨by omega⟩
  let G := P.flow.S.metric t
  obtain ⟨x⟩ := (inferInstance : Nonempty P.X)
  have hd' : 0 < Module.finrank ℝ (TangentSpace (𝓡 n) x) := by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    rw [finrank_euclideanSpace_fin]
    omega
  let : Nontrivial (TangentSpace (𝓡 n) x) := Module.nontrivial_of_finrank_pos hd'
  obtain ⟨v,hv⟩ := exists_ne (0 : TangentSpace (𝓡 n) x)
  have hr := P.pic.positive_compact ht x v hv
  rw [he] at hr
  have hc : 0 < c := pos_of_mul_pos_left hr (G.pos x _ hv).le
  have hs : 0 < 2*c := by positivity
  let H := scaleMetric (2*c) hs G
  have hm (y : P.X) (a b : TangentSpace (𝓡 n) y) :
      ricciTensor H y a b = 1/2 * H.inner y a b := by
    unfold H G
    rw [ricciTensor_scaleMetric,scaleMetric_inner,he]
    ring
  have hH := RicciShrinker.of_einstein
    (RiemannianMetricComplete.scaleMetric (P.flow.complete t ht.le) _ hs) hm
  have hp (y : P.X) : PIC2 (paperRm H y) := (P.pic t ht.le y).scale hs
  apply (lemma_2_3_or_obstruction hH hp).resolve_left
  intro hz
  have hpar := (hH.centered_iff_parallel hp).mp hz
  apply h.no_parallel ht.le
  rw [parallel_iff] at hpar ⊢
  intro y
  have hy := hpar y
  rw [curvDerivNorm_scaleMetric] at hy
  exact (div_eq_zero_iff.mp hy).resolve_right (by positivity)

end RealLeaf.Obstruction

end Paper
end AncientKRF
end
