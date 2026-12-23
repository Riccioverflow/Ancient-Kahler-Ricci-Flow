import KRFRank.HamProjection
import KRFRank.HamRays

/-! # The projection to a critical point is controlled by the one-step increase -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯


open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [CompleteSpace E] [CompactSpace M]
variable {s t a b : ℝ} {v : TangentSpace 𝓘(ℝ,E) x}

open EntropyRigidity

variable {φ : E → M}

theorem distance_critical (he : RadialChart g x φ) (hk : IsKahler g J)
    (hs : HolField g J (gradG g f)) (hx : gradFun g f x = 0) :
    ∃ (P : E →L[ℝ] E) (B : ℝ), 0 < B ∧ (∀ u, gradFun g f (φ (P u)) = 0) ∧
      ∀ᶠ u in 𝓝 (0:E), dist u (P u)^2 ≤ B * (f (rise g f 1 (φ u)) - f (φ u)) := by
  obtain ⟨P,hid,hker,hpos⟩ := kernel_projection hx
  let Q := Newton.gradNormSq g f
  have hz : Q x = 0 := (ham_square_zero hx).1
  have hv (u : E) : gradFun g f (φ (P u)) = 0 := kernel_critical he hk hs hx (hker u)
  obtain ⟨a,ha,hle⟩ := transverse_distance (P := P) hid (he.smooth_two Q) (by
    have ht : Tendsto P (𝓝 0) (𝓝 0) := by simpa using (P.continuous.continuousAt (x := 0)).tendsto
    filter_upwards [ht.eventually he.smooth] with u hu
    obtain ⟨h₁,h₂⟩ := ham_square_zero (hv u)
    simp only [Function.comp_apply,he.center,hz]
    exact ⟨h₁,chart_critical (g := g) (f := Q) hu h₂⟩)
    (fun v hv hv' => (hpos v hv hv').trans_eq (he.second _ _).symm)
  obtain ⟨K,hK,h⟩ := rise_increment g f
  refine ⟨P,a⁻¹*K,mul_pos (inv_pos.mpr ha) hK,hv,?_⟩
  filter_upwards [hle] with u hu
  simp only [Function.comp_apply,he.center,hz,sub_zero] at hu
  rw [mul_assoc,le_inv_mul_iff₀ ha]
  exact hu.trans (h (φ u))


end AncientKRF.Soliton.Hamiltonian
end
