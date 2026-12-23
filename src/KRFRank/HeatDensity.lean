import KRFRank.EntropyCost
import DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.HeatFlow

/-! # The positive heat density and its logarithmic derivatives -/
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


structure HeatDensity (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) : Prop where
  joint : ∀ T : ℝ, 0 < T → ContMDiffOn (𝓘(ℝ,ℝ).prod I) Iᵣ ∞
    (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ)
  slice : ∀ t : ℝ, 0 ≤ t → Smooth (u t)
  pos : ∀ t : ℝ, 0 ≤ t → ∀ x, 0 < u t x
  mass : ∀ t : ℝ, 0 ≤ t → (∫ x, u t x ∂μg g) = 1
  equation : ∀ (t : ℝ) (ht : 0 < t) (x : M),
    HasDerivAt (fun s => u s x) (ΔG g ⟨u t,slice t ht.le⟩ x) t

def logDensity (u : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ := Real.log (u t x)

def fisher (g : SmoothRiemannianMetric I M) (v : M → ℝ) : ℝ :=
  ∫ x, v x * gradSq g (fun y => Real.log (v y)) x ∂μg g

abbrev Q (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) : ℝ → M → ℝ :=
  liYauQuantity g (logDensity u)

theorem HeatDensity.regular (h : HeatDensity g u) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod I) Iᵣ ∞ (fun p : ℝ × M => u p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨s,x⟩ ⟨hs,_⟩
  have hs' : 0 < s := hs
  have hr : Icc 0 (s+1) ×ˢ (univ : Set M) ∈ 𝓝 (s,x) :=
    prod_mem_nhds (Icc_mem_nhds hs' (by linarith)) univ_mem
  exact ((h.joint (s+1) (by linarith)).contMDiffAt hr).contMDiffWithinAt

theorem HeatDensity.log_smooth (h : HeatDensity g u) (t : ℝ) (ht : 0 ≤ t) :
    Smooth (logDensity u t) :=
  Moser.contMDiff_log_of_pos_slice (h.slice t ht) (h.pos t ht)

theorem HeatDensity.Q_eq (h : HeatDensity g u) (ht : 0 < t) (x : M) :
    Q g u t x = - ΔG g ⟨logDensity u t,h.log_smooth t ht.le⟩ x :=
  liYauQuantity_eq_neg_laplacian (D := D₊) g u h.slice h.log_smooth h.pos ht (h.equation t ht x)

theorem HeatDensity.Q_smooth (h : HeatDensity g u) (t : ℝ) (ht : 0 < t) :
    Smooth (Q g u t) := by
  rw [funext (h.Q_eq ht)]
  exact (Δ_g_contMDiff g ⟨_,h.log_smooth t ht.le⟩).neg

theorem HeatDensity.Q_joint (h : HeatDensity g u) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod I) Iᵣ ∞ (fun p : ℝ × M => Q g u p.1 p.2) (Ioi 0 ×ˢ univ) :=
  liYauQuantity_contMDiff (D := D₊) g u h.regular h.slice h.pos

end AncientKRF.EntropyRigidity
end
