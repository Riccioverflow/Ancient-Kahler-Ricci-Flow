import KRFPropagation.Support
import KRFPropagation.First


noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Propagation
open Harnack Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000

variable [SigmaCompactSpace M] [ConnectedSpace M] {F : AncientFlow I M} {K a b L B : ℝ}

omit [BoundarylessManifold I M] in
theorem radius_cont (F : AncientFlow I M) (o x : M) (ht : t < 0) :
    ContinuousAt (fun p : ℝ × M => radius F.S o p.1 p.2) (t,x) := by
  have hc : ContinuousOn (fun p : ℝ × M => riemannianEDistOf (F.S.metric p.1) o p.2)
      (Iic 0 ×ˢ univ) := Comparison.continuousOn_riemannianEDistOf F.S.metric ordConnected_Iic
        F.onPast.smoothMetric.metricTensor_cont (fun s hs => F.complete s hs) o
  exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top (F.S.metric t) o x)).comp
    (f := fun q : ℝ × M => riemannianEDistOf (F.S.metric q.1) o q.2)
    (hc.continuousAt (prod_mem_nhds (Iic_mem_nhds ht) univ_mem))

omit [BoundarylessManifold I M] in
theorem score_cont (F : AncientFlow I M) (o x : M) (L B : ℝ) (ht : t < 0) :
    ContinuousAt (fun p : ℝ × M =>
      score F.S.scalar (front L B (radius F.S o)) p.1 p.2) (t,x) := by
  have hr := radius_cont F o x ht
  have hs : ContinuousAt (fun p : ℝ × M => F.S.scalar p.1 p.2) (t,x) :=
    F.onPast.scalarCont.continuousAt (prod_mem_nhds (Iic_mem_nhds ht) univ_mem)
  have hc : ContinuousAt (fun p : ℝ × M => clock p.1) (t,x) :=
    (clock_cont.comp continuous_fst).continuousAt
  unfold score front
  exact hs.mul (((((continuousAt_const.mul hc).add continuousAt_const).add
    (continuousAt_const.mul (profile_cont.continuousAt.comp (continuousAt_const.mul hr)))).max
    continuousAt_const).pow 2)

theorem distance_mono (h : F.KappaSolution J κ) (o y : M)
    (ht : t ≤ b) (hb : b ≤ 0) : radius F.S o b y ≤ radius F.S o t y := by
  have m := riemannianEDistOf_antitone_of_ricci_nonnegative F.S F.onPast
    (a := t) (b := b) (fun _ u => u.2.trans hb) (fun _ u => u.2.trans_le hb)
    (by
      intro r hr y v
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ricci_nonneg (h.kahler r (hr.2.le.trans hb)) y (h.bk r (hr.2.le.trans hb) y) v) o y
  exact ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) (m ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht)

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem outside {d : ℝ → M → ℝ} (hb : 0 < B) (hl : L*clock t ≤ B)
    (hw : 0 < front L B d t x) : d t x ≤ 4*B := by
  have h1 : profile (B⁻¹*d t x) ≤ 3 := by
    apply le_of_mul_le_mul_left _ hb
    unfold front at hw
    linarith
  have h2 : B⁻¹*d t x ≤ 4 := by linarith only [h1,controls (B⁻¹*d t x)]
  rwa [inv_mul_eq_div,div_le_iff₀ hb] at h2


end Propagation
end AncientKRF
