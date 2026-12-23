import KRFRank.HeatGreen
import KRFRank.HeatContinuity

/-! # Entropy dissipation for the fixed-metric heat equation -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Elliptic.Regularity
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator.Hessian.Trace

variable {u : ℝ → M → ℝ} {t : ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "D₊" => RealTimeInterval.closedInfinite 0
local notation "dimR" => (Module.finrank ℝ E : ℝ)


theorem HeatDensity.relative_eq [Nonempty M] (h : HeatDensity g u) (ht : 0 ≤ t) :
    relative g (u t) = (∫ x, u t x * logDensity u t x ∂μg g) + Real.log (surfaceArea g) := by
  have hi : Integrable (fun x => u t x * logDensity u t x) (μg g) :=
    int_of_cont g ((h.slice t ht).continuous.mul (h.log_smooth t ht).continuous)
  have hv := int_of_cont g (h.slice t ht).continuous
  have e : (fun x => u t x * Real.log (u t x * surfaceArea g)) =
      fun x => u t x * logDensity u t x + u t x * Real.log (surfaceArea g) := by
    ext x
    rw [Real.log_mul (h.pos t ht x).ne' (surfaceArea_pos g).ne',mul_add]
    rfl
  unfold relative
  rw [e,integral_add hi (hv.mul_const _),integral_mul_const,h.mass t ht,one_mul]

theorem HeatDensity.relative_deriv [Nonempty M] (h : HeatDensity g u) (ht : 0 < t) :
    HasDerivAt (fun s => relative g (u s)) (- fisher g (u t)) t := by
  have hl : ContMDiffOn (𝓘(ℝ,ℝ).prod I) Iᵣ ∞
      (fun p : ℝ × M => logDensity u p.1 p.2) (Ioi 0 ×ˢ univ) := by
    intro p hp
    exact (Real.contDiffAt_log.2 (h.pos p.1 (le_of_lt hp.1) p.2).ne').contMDiffAt.comp_contMDiffWithinAt
      p (h.regular p hp)
  have hd := (integral_time g (fun s x => u s x * logDensity u s x)
    (h.regular.mul hl) ht).1
  have e : (fun x => deriv (fun s => u s x * logDensity u s x) t) =
      fun x => logDensity u t x * ΔG g ⟨u t,h.slice t ht.le⟩ x +
        ΔG g ⟨u t,h.slice t ht.le⟩ x := by
    funext x
    have hx := h.equation t ht x
    have hp := (h.pos t ht.le x).ne'
    unfold logDensity
    refine (hx.mul (hx.log hp)).deriv.trans ?_
    field_simp
  have hi : Integrable (fun x => logDensity u t x * ΔG g ⟨u t,h.slice t ht.le⟩ x) (μg g) :=
    int_of_cont g ((h.log_smooth t ht.le).continuous.mul
    (Δ_g_contMDiff g ⟨_,h.slice t ht.le⟩).continuous)
  rw [e,integral_add hi (delta_int g (h.slice t ht.le)),
    delta_zero g (h.slice t ht.le),add_zero] at hd
  rw [h.fisher_pairing ht.le,pairing_symm g (u t),
    pairing_green g (h.log_smooth t ht.le) (h.slice t ht.le),neg_neg]
  apply (hd.add_const (Real.log (surfaceArea g))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs using h.relative_eq (le_of_lt hs)


end AncientKRF.EntropyRigidity
end
