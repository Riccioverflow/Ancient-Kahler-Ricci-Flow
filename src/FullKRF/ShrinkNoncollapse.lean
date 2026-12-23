import FullKRF.ShrinkEinstein
import FullKRF.RelativeVolume
import DifferentialGeometry.Geometry.Metric.Comparison.CompactBilipschitz

/-! # Noncollapse at the scalar scale for the compact shrinking factor -/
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

open DifferentialGeometry.Geometry.Operator

theorem compact_slice_nc [NeZero n] [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle (𝓡 n) M)] (hs : ∀ x, 0 < metricScalarAt G x)
    (hn : ∀ x, RealPropagation.RicNonneg G x) :
    ∃ k, SliceNoncollapsed G k := by
  obtain ⟨d,hd⟩ := exists_riemannianEDistOf_le_of_compact G
  obtain ⟨v,hv,hvol⟩ := exists_pos_ofReal_le_riemannianVolumeMeasure_univ G
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (metricScalar_smooth G).continuous.continuousOn
  let R := max d (Real.sqrt (1/metricScalarAt G x)) + 1
  have hr : 0 < R := by
    have hh : 0 ≤ max d (Real.sqrt (1/metricScalarAt G x)) :=
      (Real.sqrt_nonneg _).trans (le_max_right _ _)
    exact add_pos_of_nonneg_of_pos hh zero_lt_one
  let k := v / R^n
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,hk,?_⟩
  intro p r hp h
  have hh := (show metricScalarAt G x ≤ metricScalarAt G p from hx (mem_univ _)).trans
    (h p (mem_riemannianBallOf_self G p hp))
  have hle : r ≤ R := by
    have hh' := (le_div_iff₀ (sq_pos_of_pos hp)).mp hh
    have hu : r^2 ≤ 1/metricScalarAt G x := (le_div_iff₀ (hs x)).mpr (by rwa [mul_comm])
    exact (Real.le_sqrt_of_sq_le hu).trans
      ((le_max_right d _).trans (le_add_of_nonneg_right zero_le_one))
  have he : riemannianBallOf G p R = univ := by
    apply eq_univ_of_forall
    intro y
    exact (hd p y).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr
      ((le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)))
  have hR : ENNReal.ofReal (k * R^n) ≤ Factor.vol G p R := by
    rw [Factor.vol,he,show k * R^n = v from div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
    exact hvol
  have hric (y) (w : TangentSpace (𝓡 n) y) : 0 ≤ ricciTensor G y w w := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact hn y w
  rw [finrank_euclideanSpace_fin,← ENNReal.ofReal_pow hp.le,← ENNReal.ofReal_mul hk.le]
  exact relative_bishop hp hle isClosed_closure.isCompact hric hR

theorem CompactShrink.nc [NeZero n] (C : CompactShrink.{u} n) : ∃ k, SliceNoncollapsed C.g k := by
  let : IsManifold (𝓡 n) 1 C.X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace C.X := Manifold.metrizableSpace (𝓡 n) C.X
  let : T3Space C.X := inferInstance
  let : T2Space (TangentBundle (𝓡 n) C.X) := inferInstance
  exact compact_slice_nc C.scal_pos (fun x => (C.pic x).ricci x)

end Paper
end AncientKRF
end
