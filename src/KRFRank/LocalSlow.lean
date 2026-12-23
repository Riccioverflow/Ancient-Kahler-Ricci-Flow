import KRFRank.TransferTerminal
import KRFRank.CriticalDistance
import KRFRank.UniformLocal
import KRFRank.LocalDerivative
import KRFRank.HeightNeighborhood

/-! # Uniform slow subspaces for orbit segments contained in one radial chart -/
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
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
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

open Band.Window Frankel
variable {f₁ f₂ : C^∞⟮𝓘(ℝ,E),M;ℝ⟯} {c d : ℝ}

variable [NeZero (Module.finrank ℝ E)] {S : Set M} {k : ℕ} {φ : E → M} {ψ : M → E}

theorem RiseChart.locally_slow (h : RiseChart g f x φ ψ)
    (hk : IsKahler g J) (hs : HolField g J (gradG g f)) (hc : Controlled g f)
    (hS : CriticalSubset g f S d k) (hx : x ∈ S) :
    LocallySlow g f k x := by
  obtain ⟨r,hr,hr',hd⟩ := hS.decay hc
  obtain ⟨C,hC⟩ := chart_comparison h.chart
  have hpos := one_pos.trans_le hC.self_of_nhds.one
  obtain ⟨P,B,hB,hp,hq⟩ := distance_critical h.chart hk hs h.fixed
  have hp' : Tendsto P (𝓝 0) (𝓝 0) := by simpa using (P.continuous.continuousAt (x := 0)).tendsto
  let R := localStep g f φ ψ
  let D := fun z => f (rise g f 1 (φ z)) - f (φ z)
  have ht : ∀ᶠ z in 𝓝 (0:E), R (P z) = P z ∧ Band.Terminal (fderiv ℝ R (P z)) C k := by
    filter_upwards [hp'.eventually h.stationary,hp'.eventually (h.tests hS hx hC)] with z hz hz'
    exact ⟨hz (hp z),hz' (hp z)⟩
  obtain ⟨δ,hδ,Z,hZ,hb⟩ := Band.local_derivative (D := D) h.regular hr hr' hpos hB ht hq
  obtain ⟨U,ho,hU,hu,hd'⟩ := hd δ hδ
  have hw : ∀ᶠ y in 𝓝 x, y ∈ U ∧ φ (ψ y) = y ∧ ψ y ∈ Z ∧
      Comparable g (φ (ψ y)) (chartLinear φ (ψ y)) C ∧ StepRelation g f φ R (ψ y) := by
    filter_upwards [ho.mem_nhds (hU hx),h.right,h.to_center hZ,h.to_center.eventually hC,
      h.to_center.eventually h.differential] with y hy hy' hy'' h₁ h₂
    exact ⟨hy,hy',hy'',h₁,h₂⟩
  obtain ⟨W,hW,ho',hx'⟩ := mem_nhds_iff.mp hw
  refine ⟨W,ho'.mem_nhds hx',C*((2*C ^ 2)^2*C),by positivity,fun y n hy => ?_⟩
  let z (i : ℕ) := ψ (rise g f i y)
  have he (i : ℕ) (hi : i ≤ n) : φ (z i) = rise g f i y := (hW (hy i hi)).2.1
  have hz (i : ℕ) (hi : i < n) : z (i+1) = R (z i) := by
    change ψ (rise g f (i+1 : ℕ) y) = ψ (rise g f 1 (φ (z i)))
    rw [he i hi.le,rise_succ]
  refine transfer_terminal y he (fun i hi => (hW (hy i hi)).2.2.2.1)
    (fun i hi => (hW (hy i hi.le)).2.2.2.2) hz ?_
  refine hb z (altitude g f d y) n (fun i hi => (hW (hy i hi.le)).2.2.1) hz
    (fun i hi => ?_) (fun i hi => hd' y i (hW (hy i hi.le)).1) ?_ ?_
  · simp only [D,he i hi.le,altitude,rise_succ,sub_sub_sub_cancel_right]
  · exact (neg_le_abs _).trans (hu _ (hW (hy 0 (Nat.zero_le n))).1)
  exact (le_abs_self _).trans (hu _ (hW (hy n le_rfl)).1)


end AncientKRF.Soliton.Hamiltonian
end
