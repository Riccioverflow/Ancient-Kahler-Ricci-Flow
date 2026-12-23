import KRFRank.HorizontalProjection
import KRFRank.SmallChartDerivative

/-! # Tangent quadratic tests for the distance penalty on a compact horizontal set -/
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

theorem cone_contact_radius {a b C D ε z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w)
    (hD : (D-C)*(2*Real.sqrt z) = ε) (hε : 0 < ε)
    (hm : b - C*w - ε * Real.sqrt w ≤ a - C*z - ε * Real.sqrt z)
    (hh : a - D*z ≤ b - D*w) : w = z := by
  have hd : 0 < D-C := pos_of_mul_pos_left (show 0 < (D-C)*(2*Real.sqrt z) by rw [hD]; exact hε) (by positivity)
  have hs : Real.sqrt w - Real.sqrt z = 0 := by
    by_contra hn
    have h₁ := mul_pos hd (sq_pos_of_ne_zero hn)
    rw [sub_sq,Real.sq_sqrt hw,Real.sq_sqrt hz.le] at h₁
    rw [← hD] at hm
    have h₂ := congrArg (fun x => (D-C)*2*x) (Real.sq_sqrt hz.le)
    linarith
  rw [← Real.sq_sqrt hw,sub_eq_zero.mp hs,Real.sq_sqrt hz.le]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem cone_maximum (h : HorizontalSet g S) (B : B₂)
    (β : SmoothBumpFunction I x) (r : E) (C ε : ℝ) :
    ∃ q ∈ S, ∀ p ∈ S,
      formOn B p - C * chartCost β r p.proj - ε * Real.sqrt (chartCost β r p.proj) ≤
      formOn B q - C * chartCost β r q.proj - ε * Real.sqrt (chartCost β r q.proj) := by
  have hc : Continuous (fun p : TM => chartCost β r p.proj) :=
    (chartCost_smooth β r).continuous.comp (FiberBundle.continuous_proj E (TangentSpace I))
  have hb : Continuous (formOn B) := continuous_test_form B
  obtain ⟨p,hp,hm⟩ := h.compact.exists_isMaxOn h.nonempty <|
    ((hb.sub (continuous_const (y := C) |>.mul hc)).sub
      (continuous_const (y := ε) |>.mul (Real.continuous_sqrt.comp hc))).continuousOn
  exact ⟨p,hp,fun _ hq => hm hq⟩

end HorizontalSet

end AncientKRF.TwoPlanes
end
