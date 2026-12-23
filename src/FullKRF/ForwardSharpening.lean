import FullKRF.ForwardRecords
import FullKRF.ForwardArea
import FullKRF.ForwardAsymptotic
import FullKRF.PICLimit
import FullKRF.PicNatural

/-! # Uniform pinching and its asymptotic improvement on normalized samples -/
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
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.RicciFlow

namespace Forward

variable [CompactSpace M] {T : ℝ}

open Isotropic Isotropic.Deform Isotropic.Pinching
variable [SimplyConnectedSpace M] [NeZero n] (P : FlowTo (F.S.metric (-1)) T)

local notation "Iₙ" => (𝓡 n)
local notation "Idn" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
local notation "gₜ" => P.S.metric t

structure Sharpening (B : Samples n M) : Prop where
  center : ∀ i, (B.flow i).S.scalar 0 (B.point i) = 1
  nonneg : ∀ i x, RealPropagation.RicNonneg ((B.flow i).S.metric 0) x
  initial : ∃ s, 0 < s ∧ ∀ i, Holds ((B.flow i).S.metric 0) s ∧ floor ((B.flow i).S.metric 0) s
  improved : ∀ b : ℝ, b < 1 / (n:ℝ) → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
    ∀ x : M, δ ≤ (B.flow i).S.scalar 0 x → ∀ v : TangentSpace Iₙ x,
    b * (B.flow i).S.scalar 0 x * ((B.flow i).S.metric 0).inner x v v ≤
      ricciTensor ((B.flow i).S.metric 0) x v v

theorem sharpening (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1)))
    (hm : isMaximalAtTerminalTime P.S 0 T) : ∃ B : Samples n M, Sharpening B := by
  obtain ⟨B,τ,Q,hq,hT,ht,hp,hg⟩ := record_samples P h hi hm
  obtain ⟨s,hs,_,ha⟩ := pinching P h hi
  refine ⟨B,⟨hp,?_,⟨s,hs,?_⟩,?_⟩⟩
  · intro i x
    rw [hg]
    exact (((strict_forward P h hi (ht i)).weak x).scale (hq i)).ricci x
  · intro i
    rw [hg]
    exact ⟨((ha _ (ht i)).1.scale (hq i)).holds,(ha _ (ht i)).2.scale (hq i)⟩
  intro b hb δ hδ
  obtain ⟨C,hC⟩ := high_ricci P h hi hb
  filter_upwards [hT.eventually (eventually_ge_atTop (C/δ))] with i hi' x hx v
  change δ ≤ metricScalarAt ((B.flow i).S.metric 0) x at hx
  rw [hg,scalar_scale] at hx
  have hu := (le_inv_mul_iff₀ (hq i)).mp hx
  have ha := hC _ (ht i) x (((div_le_iff₀ hδ).mp hi').trans hu) v
  change b * metricScalarAt ((B.flow i).S.metric 0) x * _ ≤ _
  rw [hg,scalar_scale,scaleMetric_inner,ricciTensor_scaleMetric]
  refine le_trans (le_of_eq ?_) ha
  have hh := hq i
  field_simp

end Forward

end Paper
end AncientKRF
end
