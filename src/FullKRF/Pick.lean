import FullKRF.NegativeTime
import FullKRF.SelectTime
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpaceProper
import DifferentialGeometry.Geometry.Metric.Distance.Scaling

/-! # Curvature selection on expanding balls for ancient Kähler solutions -/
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

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.TensorField

variable {Q L A : ℝ}

def enlarged (F : AncientFlow (𝓡 n) M) (hb : b < 0) (hq : 0 < Q) :
    AncientFlow (𝓡 n) M where
  S := F.zoom b hq
  complete _ hs := (F.complete _ (add_nonpos hb.le (div_nonpos_of_nonpos_of_nonneg hs hq.le))).scaleMetric _ hq
  smooth := F.zoom_smooth b hq _ (fun _ hs => add_nonpos hb.le (div_nonpos_of_nonpos_of_nonneg hs hq.le))
  equation _ hs x v w := (F.zoom_equation b hq (add_neg_of_neg_of_nonpos hb
    (div_nonpos_of_nonpos_of_nonneg hs hq.le)) x v w).hasDerivWithinAt

theorem KahlerData.enlarged (h : KahlerData F J κ) (hb : b < 0) (hq : 0 < Q) :
    KahlerData (Paper.enlarged F hb hq) J κ := by
  have hs (s : ℝ) (h : s ≤ 0) : b + s/Q ≤ 0 :=
    add_nonpos hb.le (div_nonpos_of_nonpos_of_nonneg h hq.le)
  exact ⟨fun s h' => (h.kahler _ (hs s h')).scale hq,
    fun s h' x => (h.bk _ (hs s h') x).scale (h.kahler _ (hs s h')) hq,
    fun s h' => (noncollapse_scale_iff _ hq κ).mpr (h.nc _ (hs s h'))⟩

variable [ConnectedSpace M]

theorem KahlerData.terminal_dist_le (h : KahlerData F J κ) (hb : b < 0) (hq : 0 < Q)
    (x y : M) (hl : 0 ≤ L)
    (hy : y ∈ riemannianClosedBallOf ((Paper.enlarged F hb hq).S.metric 0) x L) :
    Real.sqrt Q * (riemannianEDistOf (F.S.metric 0) x y).toReal ≤ L := by
  have m := riemannianEDistOf_antitone_of_ricci_nonnegative F.S F.onPast
    (a := b) (b := 0) (fun _ u => u.2) (fun _ u => u.2)
    (by
      intro r hr z v
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ricci_nonneg (h.kahler r hr.2.le) z (h.bk r hr.2.le z) v) x y
  have hm := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _)
    (m ⟨le_rfl,hb.le⟩ ⟨hb.le,le_rfl⟩ hb.le)
  apply (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg Q)).trans
  change riemannianEDistOf (scaleMetric Q hq (F.S.metric (b+0/Q))) x y ≤ ENNReal.ofReal L at hy
  rw [zero_div,add_zero] at hy
  have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  rwa [ENNReal.toReal_ofReal hl, riemannianEDistOf_toReal_scaleMetric] at hd

theorem KahlerData.pick (h : KahlerData F J κ) [NeZero n] (hb : b < 0)
    (hu : ∀ C : ℝ, ∃ t ≤ b, ∃ x, C < F.S.scalar t x)
    (ha : 0 < A) (hl : 0 ≤ L) :
    ∃ (G : AncientFlow (𝓡 n) M) (x : M), KahlerData G J κ ∧ G.S.scalar (-A) x = 1 ∧
      ∀ s ∈ Icc (-L) 0, ∀ y ∈ riemannianClosedBallOf (G.S.metric 0) x L, G.S.scalar s y ≤ 4 := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : MetricSpace M := inducedMetricSpace (F.S.metric 0)
  let : ProperSpace M := inducedMetricSpace_properSpace_of_riemannianMetricComplete (F.complete 0 le_rfl)
  obtain ⟨r,x,Q,hQ,hr,h1,hw⟩ := select_time (R := fun z : ℝ × M => F.S.scalar z.1 z.2)
    hb ha hl F.onPast.scalarCont hu
  have hp := zero_lt_one.trans hQ
  refine ⟨Paper.enlarged F hr hp,x,h.enlarged hr hp,?_,?_⟩
  · change (F.zoom r hp).scalar (-A) x = 1
    rw [F.zoom_scalar,show F.S.scalar (r + -A/Q) x = Q from h1,inv_mul_cancel₀ hp.ne']
  intro s hs y hy
  change (F.zoom r hp).scalar s y ≤ 4
  rw [F.zoom_scalar,← div_eq_inv_mul,div_le_iff₀ hp]
  exact hw s hs y (h.terminal_dist_le hr hp x y hl hy)

end Paper
end AncientKRF
end
