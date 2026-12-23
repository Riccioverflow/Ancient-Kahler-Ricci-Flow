import KRFRank.ConeComparison

/-! # At a maximum with a distance penalty, small derivatives force zero cost -/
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


namespace HorizontalSet
omit [BoundarylessManifold I M] [CompleteSpace E]

theorem cone_zero (h : HorizontalSet g S) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    {β : SmoothBumpFunction I x} {r : E} {q : TM} (hq : q ∈ S)
    (hm : ∀ p ∈ S,
      formOn B p - C * chartCost β r p.proj - ε * Real.sqrt (chartCost β r p.proj) ≤
      formOn B q - C * chartCost β r q.proj - ε * Real.sqrt (chartCost β r q.proj))
    (hl : ∀ y, chartCost β r y ≤ chartCost β r q.proj →
      y ∈ (extChartAt I x).source ∧ (β =ᶠ[𝓝 y] 1) ∧
      ∀ u : TangentSpace I y, (⟨y,u⟩ : TM) ∈ S →
      ∀ w : E, |chartFunctional g B x ⟨y,u⟩ w| ≤ ε/2 * ‖w‖) :
    chartCost β r q.proj = 0 := by
  by_contra hn
  let z := chartCost β r q.proj
  have hz : 0 < z := lt_of_le_of_ne (chartCost_nonneg β r q.proj) (Ne.symm hn)
  let D := ε/(2*Real.sqrt z) + C
  have hD : (D-C)*(2*Real.sqrt z) = ε := by
    unfold D
    rw [add_sub_cancel_right,div_mul_cancel₀ _ (by positivity)]
  let f : Fn := ⟨fun y => D*chartCost β r y,contMDiff_const.mul (chartCost_smooth β r)⟩
  obtain ⟨p,hp,hh,hd⟩ := h.test q hq B f
  have he : chartCost β r p.proj = z :=
    cone_contact_radius hz (chartCost_nonneg β r p.proj) hD hε (hm p hp) hh
  obtain ⟨hs,hb,hsmall⟩ := hl p.proj he.le
  let w := extChartAt I x p.proj - r
  have hw : ‖w‖^2 = z := (chartCost_eq β hb.self_of_nhds).symm.trans he
  have hf : HasDerivAt (fun t : ℝ => D*t) D (‖w‖^2) := by
    simpa only [mul_one] using (hasDerivAt_id' (‖w‖^2)).const_mul D
  have hd' := chartCost_radial (r := r) hs hb hf f.contMDiff
  have hv : chartFunctional g B x p w = D * (2*‖w‖^2) :=
    (hd _).trans hd'
  have hl' : D * (2*‖w‖^2) ≤ ε/2 * ‖w‖ := by
    rw [← hv]
    exact (le_abs_self _).trans (hsmall p.2 hp w)
  have hsq : Real.sqrt z = ‖w‖ := by rw [← hw,Real.sqrt_sq (norm_nonneg _)]
  rw [hsq] at hD
  have hn' : 0 < ‖w‖ := hsq ▸ Real.sqrt_pos.mpr hz
  have hd'' := congrArg (fun a => a * ‖w‖) hD
  linarith [mul_pos hε hn',mul_nonneg hC (sq_nonneg ‖w‖)]

end HorizontalSet

end AncientKRF.TwoPlanes
end
