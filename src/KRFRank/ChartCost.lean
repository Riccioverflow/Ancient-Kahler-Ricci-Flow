import KRFRank.TangentSlot
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.BumpFunction
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

/-! # Smooth penalties agreeing with squared chart distance near the center -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


omit [BoundarylessManifold I M] [CompleteSpace E] [I.Boundaryless]

variable (β : SmoothBumpFunction I x)

def chartCost (r : E) (y : M) : ℝ :=
  ‖β y • extChartAt I x y - r‖^2 + (1-β y)^2

theorem chartCost_smooth (r : E) : ContMDiff I Iᵣ ∞ (chartCost β r) := by
  have hs : ContDiff ℝ ∞ (fun a : E => ‖a-r‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact (hs.contMDiff.comp (β.contMDiff_smul contMDiffOn_extChartAt)).add
    ((contMDiff_const.sub β.contMDiff).pow 2)

theorem chartCost_continuous : Continuous (fun q : E × M => chartCost β q.1 q.2) := by
  have hc := (β.contMDiff_smul contMDiffOn_extChartAt).continuous
  exact (((hc.comp continuous_snd).sub continuous_fst).norm.pow 2).add
    ((continuous_const.sub (β.continuous.comp continuous_snd)).pow 2)

omit [T2Space M] [IsManifold I ∞ M] in
theorem chartCost_nonneg (r : E) (y : M) : 0 ≤ chartCost β r y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [T2Space M] [IsManifold I ∞ M] in
theorem chartCost_eq {r : E} {y : M} (hy : β y = 1) :
    chartCost β r y = ‖extChartAt I x y - r‖^2 := by
  simp [chartCost,hy]

omit [T2Space M] [IsManifold I ∞ M] in
theorem chartCost_pos {y : M} (hy : y ≠ x) : 0 < chartCost β (extChartAt I x x) y := by
  by_cases h : β y = 1
  · rw [chartCost_eq β h]
    have hs : y ∈ (extChartAt I x).source := by
      rw [extChartAt_source]
      exact β.support_subset_source (show β y ≠ 0 from h ▸ one_ne_zero)
    have hn : extChartAt I x y ≠ extChartAt I x x :=
      fun he => hy ((extChartAt I x).injOn hs (mem_extChartAt_source x) he)
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h)))

theorem chartCost_near [CompactSpace M] {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ d > (0:ℝ), ∀ᶠ r in 𝓝 (extChartAt I x x), ∀ y,
      chartCost β r y ≤ d → y ∈ W := by
  have hc : IsCompact (interior W)ᶜ := isClosed_compl_iff.mpr isOpen_interior |>.isCompact
  have hh : ∀ᶠ q : ℝ × E in 𝓝 (0, extChartAt I x x), ∀ y ∈ (interior W)ᶜ,
      q.1 < chartCost β q.2 y := by
    apply hc.eventually_forall_of_forall_eventually
    intro y hy
    have hp := chartCost_pos β (y := y)
      (by rintro rfl; exact hy (mem_interior_iff_mem_nhds.mpr hW))
    exact (continuousAt_fst.fst.eventually_lt
      ((chartCost_continuous β).comp (continuous_fst.snd.prodMk continuous_snd)).continuousAt hp)
  rw [nhds_prod_eq] at hh
  have hpos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd'⟩ := (hpos.and (hh.curry.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨d,hd,?_⟩
  filter_upwards [hd'] with r hr
  intro y hy
  by_contra hn
  exact (hr y (fun hi => hn (interior_subset hi))).not_ge hy


end AncientKRF.TwoPlanes
end
