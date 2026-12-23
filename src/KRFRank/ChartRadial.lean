import KRFRank.ChartCost

/-! # Derivatives of localized radial penalties -/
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


variable {β : SmoothBumpFunction I x} {r : E} {y : M}

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem chartCost_radial (hs : y ∈ (extChartAt I x).source) (hb : β =ᶠ[𝓝 y] 1)
    {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a (‖extChartAt I x y-r‖^2))
    (hc : ContMDiff I Iᵣ ∞ (fun q => f (chartCost β r q))) :
    let v := extChartAt I x y-r
    mvfderiv (I := I) (fun q => f (chartCost β r q)) y
      (tangentConstInChart (I := I) x v y) = a * (2 * ‖v‖^2) := by
  let z := extChartAt I x y
  let F := fun q => f (chartCost β r q)
  have ht : (extChartAt I x).target ∈ 𝓝 z :=
    extChartAt_target_mem_nhds' ((extChartAt I x).map_source hs)
  have h₀ := continuousAt_extChartAt_symm' hs
  have hh : ∀ᶠ p in 𝓝 z, β ((extChartAt I x).symm p) = 1 := by
    have hv : ∀ᶠ q in 𝓝 ((extChartAt I x).symm (extChartAt I x y)), β q = 1 := by
      rw [(extChartAt I x).left_inv hs]
      exact hb
    exact h₀.eventually hv
  have he : writtenInExtChartAt I Iᵣ x F =ᶠ[𝓝 z] fun p => f (‖p-r‖^2) := by
    filter_upwards [ht,hh] with p hp hp'
    rw [writtenInExtChartAt,extChartAt_model_space_eq_id]
    change f (chartCost β r ((extChartAt I x).symm p)) = _
    rw [chartCost_eq β hp',(extChartAt I x).right_inv hp]
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const r).norm_sq
  have hd' := hf.hasFDerivAt.comp z hd
  have hfd := hd'.congr_of_eventuallyEq he
  dsimp only
  rw [mvfderiv_tangentConstInChart_eq_fderiv (I := I) (x := x)
    (by simpa only [extChartAt_source] using hs) (hc.mdifferentiable (by simp) y)]
  change fderiv ℝ (writtenInExtChartAt I Iᵣ x F) z (z-r) = a * (2 * ‖z-r‖^2)
  rw [hfd.fderiv]
  simp
  rw [← real_inner_self_eq_norm_sq,inner_sub_left]
  ring


end AncientKRF.TwoPlanes
end
