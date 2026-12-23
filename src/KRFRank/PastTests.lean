import KRFRank.PastJets

/-! # Continuity of spatial test coefficients inside the ancient interval -/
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

namespace Harnack.Past
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)
variable [SigmaCompactSpace M]

open Harnack.Local
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem metric_section (h : DataOnPast S J)
    (hτ : Continuous τ) (hb : Continuous b) (z : P) (ht : τ z < 0) (V W : VF I M) :
    ContinuousAt (fun q => ip (S.metric (τ q)) (b q) (V (b q)) (W (b q))) z := by
  have c := along_two h.solution.smoothMetric.metricTensor_cont hτ hb (z := z) (Iic_mem_nhds ht) V W
  simp only [MetricCompatibility.Tensor.metricTensorField_apply] at c
  exact c

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem k_section (h : DataOnPast S J)
    (hτ : Continuous τ) (hb : Continuous b) (z : P) (ht : τ z < 0) (U V W X : VF I M) :
    ContinuousAt (fun q => kForm (S.metric (τ q)) (b q)
      (U (b q)) (V (b q)) (W (b q)) (X (b q))) z := by
  have c := along_four h.solution.rm04Cont hτ hb (z := z) (Iic_mem_nhds ht) U V W X
  simp only [kForm_eval,paperRm]
  exact c.neg

omit [BoundarylessManifold I M] in
theorem p_section (h : DataOnPast S J)
    (hτ : Continuous τ) (hb : Continuous b) (z : P) (ht : τ z < 0) (U V W : VF I M) :
    ContinuousAt (fun q => pForm (S.metric (τ q)) (b q)
      (U (b q)) (V (b q)) (W (b q))) z := by
  have c := nablaRicci_cont S h.solution
  simp only [pForm_eval,hamiltonPAt,hamiltonP_apply]
  exact (along_three c hτ hb (Iio_mem_nhds ht) U V W).sub (along_three c hτ hb (Iio_mem_nhds ht) V U W)

omit [BoundarylessManifold I M] in
theorem m_section (h : DataOnPast S J)
    (hτ : Continuous τ) (hb : Continuous b) {a : ℝ} (hz : a < τ z) (ht : τ z < 0) (V W : VF I M) :
    ContinuousAt (fun q => mForm (clock a (τ q)) (S.metric (τ q)) (b q)
      (V (b q)) (W (b q))) z := by
  have c := hamiltonMAt_origin_family_continuous S h.solution a
    (K := Ioo a 0) (fun _ hp => hp.2) (fun _ hp => hp.1)
  apply (along_two c hτ hb (z := z) (Ioo_mem_nhds hz ht) V W).congr_of_eventuallyEq
  filter_upwards [hτ.continuousAt.eventually (Ioi_mem_nhds hz)] with q hq
  rw [mForm_eval,hamiltonMAt,clock_elapsed hq]

variable {w v : ∀ q, TangentSpace I (b q)}
  {a : ℝ} {ρ : ℝ → M → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem metric (h : DataOnPast S J) (hτ : Continuous τ) (hb : Continuous b) (ht : τ z < 0)
    (hw : Slot I z b w) (hv : Slot I z b v) :
    ContinuousAt (fun q => ip (S.metric (τ q)) (b q) (w q) (v q)) z :=
  slot_two hw hv _ (metric_section h hτ hb z ht)

theorem test (h : DataOnPast S J) (hτ : Continuous τ) (hb : Continuous b) (ht : τ z < 0)
    (hz : a < τ z) (hw : Slot I z b w) (hv : Slot I z b v) :
    ContinuousAt (fun q => ((system h a).D (τ q) (b q)).test (w q) (v q)) z := by
  have hm := slot_two hw hw (fun q => mForm (clock a (τ q)) (S.metric (τ q)) (b q))
    (m_section h hτ hb hz ht)
  have hp := slot_three hw hv hw (fun q => pForm (S.metric (τ q)) (b q))
    (p_section h hτ hb z ht)
  have hk := slot_four hw hv hw hv (fun q => kForm (S.metric (τ q)) (b q))
    (k_section h hτ hb z ht)
  exact (hm.add (continuousAt_const.mul hp)).add hk

theorem perturbed_at (h : DataOnPast S J) (hτ : Continuous τ) (hb : Continuous b) (ht : τ z < 0)
    (hz : a < τ z) (hw : Slot I z b w) (hv : Slot I z b v)
    (hρ : ContinuousAt (fun p : ℝ × M => ρ p.1 p.2) (τ z,b z)) (ε L : ℝ) :
    ContinuousAt (fun q => (system h a).test ρ ε L a (τ q) (b q) (w q) (v q)) z := by
  have hψ : ContinuousAt (fun q => psi ε L a (τ q)) z :=
    (psi_deriv ε L a _).continuousAt.comp hτ.continuousAt
  have hδ : ContinuousAt (fun q => deltaFactor ε L a (τ q)) z :=
    (deltaFactor_deriv ε L a _ hz).continuousAt.comp hτ.continuousAt
  have hr : ContinuousAt (fun q => ρ (τ q) (b q)) z :=
    ContinuousAt.comp (f := fun q => (τ q,b q)) hρ (hτ.prodMk hb).continuousAt
  have hj := hw.rotate (h.kahler 0)
  have hp := (test h hτ hb ht hz hw hv).add (test h hτ hb ht hz hj hv)
  exact hp.add (((hδ.mul hr).add (hψ.mul (metric h hτ hb ht hv hv))).mul (metric h hτ hb ht hw hw))

theorem unit_slot (h : DataOnPast S J) (hτ : Continuous τ) (hb : Continuous b) (ht : τ z < 0)
    (V : Idx → VF I M) {u : P → E} (hu : ContinuousAt u z)
    (hinj : Function.Injective (basisMap V (b z))) (hne : u z ∈ Metric.sphere (0:E) 1)
    (a : ℝ) :
    Slot I z b (fun q => direction ((system h a).g (τ q) (b q)) (basisMap V (b q)) (u q)) := by
  have hn : u z ≠ 0 := by
    intro hh
    simp [hh] at hne
  have hd := basis_slot V b hu
  have hc := metric h hτ hb ht hd hd
  have hp := (system h a).positive (τ z) (b z) (basisMap V (b z) (u z))
    (fun hh => hn (hinj (hh.trans (map_zero _).symm)))
  exact hd.smul (hc.sqrt.inv₀ (Real.sqrt_pos.mpr hp).ne')

variable {a b' K : ℝ} {ρ : ℝ → M → ℝ}

theorem past (h : DataOnPast S J) (r : Exhaustion S ρ K a b') (hb : b' < 0)
    (ε L t : ℝ) (ht : t ∈ Ioc a b') (x : M) (w v : TangentSpace I x) :
    ContinuousWithinAt (fun s => (system h a).test ρ ε L a s x w v) (Iio t) t := by
  exact (perturbed_at h continuous_id continuous_const (ht.2.trans_lt hb) ht.1 (slot_const t x w)
    (slot_const t x v) (r.cont (t,x) ht) ε L).continuousWithinAt

end Harnack.Past
end AncientKRF
end
