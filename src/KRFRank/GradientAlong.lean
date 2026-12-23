import KRFRank.GeodesicPotential
import KRFRank.SolitonWeights

/-! # First covariant derivative of the gradient along a weight direction -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
variable {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ} {A : M ≃ₘ⟮I,I⟯ M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
variable {b : ℝ}

variable {f : C^∞⟮I,M;ℝ⟯}

local notation "D" => velocity (I := I) γ
variable {a : ℝ}
local notation "G" => (fun s => gradFun g f (γ s))

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem grad_along_diff (g : SmoothRiemannianMetric I M) (f : C^∞⟮I,M;ℝ⟯)
    (hc : ContMDiff Iᵣ I ∞ γ) (t : ℝ) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ (fun s => gradFun g f (γ s)) t) t := by
  have he : ContMDiffAt Iᵣ I.tangent ∞
      (fun s => (⟨γ s,gradFun g f (γ s)⟩ : TangentBundle I M)) t :=
    ((gradG g f).contMDiff.comp hc).contMDiffAt
  exact ((contMDiffAt_tangentField_iff (V := fun s => gradFun g f (γ s))).mp he).2.differentiableAt
    (by simp)

omit [CompleteSpace E] in
theorem Weight.grad_along (hv : Weight g (γ 0) (D 0) a) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hc : ContMDiff Iᵣ I ∞ γ) :
    covDerivAlong (I := I) g γ G 0 = a • D 0 := by
  apply inner_ext_at g (γ 0)
  intro w
  obtain ⟨W,hW,h⟩ := line_transport hk hc w
  have hw := h.self_of_nhds.1
  have hd := FirstVariation.inner_deriv_at (I := I) (n := ∞) (by simp) g γ G W 0
    hc.contMDiffAt (grad_along_diff g f hc 0) hw.1
  have h₁ := hd.unique (grad_pair_deriv f hc hw)
  rw [hw.2,map_zero,add_zero,hW] at h₁
  have h₂ := hs (γ 0) (D 0) w
  rw [← inner_ricciSharp,hv,map_smul,smul_apply,smul_eq_mul] at h₂
  rw [map_smul,smul_apply,smul_eq_mul]
  linarith only [h₁,h₂]

end AncientKRF.Soliton
end
