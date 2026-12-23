import KRFRank.ConeContact
import KRFRank.FiberSupport

/-! # A local bound on differences of fiberwise maxima -/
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

theorem support_compare (h : HorizontalSet g S)
    {C ε d R : ℝ} (hC : 0 < C) (hε : 0 < ε) (hCd : 2*R+1 ≤ C*d)
    (hR : ∀ p ∈ S, |formOn B p| ≤ R)
    {β : SmoothBumpFunction I x} {y : M} (hy : y ∈ (extChartAt I x).source)
    {p : TM} (hp : p ∈ S) (hb : β p.proj = 1)
    (hh : let t := ‖extChartAt I x p.proj - extChartAt I x y‖
          C*t^2 + ε*t ≤ 1)
    (hl : ∀ z, chartCost β (extChartAt I x y) z ≤ d →
      z ∈ (extChartAt I x).source ∧ (β =ᶠ[𝓝 z] 1) ∧
      ∀ u : TangentSpace I z, (⟨z,u⟩ : TM) ∈ S →
      ∀ w : E, |chartFunctional g B x ⟨z,u⟩ w| ≤ ε/2 * ‖w‖) :
    let t := ‖extChartAt I x p.proj - extChartAt I x y‖
    formOn B p - fiberSupport S B y ≤ C*t^2 + ε*t := by
  let r := extChartAt I x y
  obtain ⟨q,hq,hm⟩ := h.cone_maximum B β r C ε
  have hk := hm p hp
  rw [chartCost_eq β hb,Real.sqrt_sq (norm_nonneg _)] at hk
  have hd : chartCost β r q.proj ≤ d := by
    apply le_of_mul_le_mul_left _ hC
    have hp' := (abs_le.mp (hR p hp)).1
    have hq' := (abs_le.mp (hR q hq)).2
    have hn := mul_nonneg hε.le (Real.sqrt_nonneg (chartCost β r q.proj))
    dsimp only at hh
    unfold r at *
    linarith
  have hz := h.cone_zero hC.le hε hq hm (fun z h' => hl z (h'.trans hd))
  obtain ⟨hs,hβ,_⟩ := hl q.proj hd
  rw [hz,Real.sqrt_zero,mul_zero,mul_zero,sub_zero,sub_zero] at hk
  rw [chartCost_eq β hβ.self_of_nhds] at hz
  have he : q.proj = y := (extChartAt I x).injOn hs hy (by simpa [sub_eq_zero,r] using hz)
  have hle := h.le_support B hq
  rw [he] at hle
  dsimp only
  unfold r at hk
  linarith

end HorizontalSet

end AncientKRF.TwoPlanes
end
