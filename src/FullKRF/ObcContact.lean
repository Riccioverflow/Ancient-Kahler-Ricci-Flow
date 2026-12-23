import FullKRF.ObcTime
import FullKRF.ObcLaplacian
import KRFJets.Calculus

/-! # Exclusion of an interior first contact with the perturbed barrier -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology
variable [T2Space M] [BoundarylessManifold I M]
variable [CompleteSpace E] [SigmaCompactSpace M]
  {F : AncientFlow I M} {t : ℝ} {d l : ℝ → ℝ} {r c : ℝ}
local notation "gₜ" => F.S.metric t
local notation "Rk" => Module.finrank ℝ E

open Harnack.Jets
variable [I.Boundaryless] [NeZero (Module.finrank ℝ E)] {L : ℝ} {f : ℝ → M → ℝ}

/-- The curvature bound is required only at the contact point. The scalar
support need only have two spatial derivatives and a time derivative there. -/
theorem no_contact (hk : IsKahler (gₜ) J) (ht : t < 0)
    (hu : (gₜ).inner x u u = 1) (hv : (gₜ).inner x v v = 1)
    (hL : 0 ≤ L) (hrm : rmNorm (gₜ) x ≤ L)
    (hf : ScalarJet F.S t x f c) (hf₀ : 0 ≤ f t x) (hf₁ : -(f t x)^2 / 2 ≤ c)
    (hd : HasDerivAt d (cost Rk L * d t) t) (hd₀ : 0 < d t) (hd₁ : d t ≤ 1)
    (hm : test (gₜ) J (f t x) (d t) u v = 0)
    (hb : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace I y, 0 ≤ test (gₜ) J (f t y) (d t) a b)
    (hp : ∀ᶠ s in 𝓝[<] t, 0 ≤ test (F.S.metric s) J (f s x) (d s) u v) : False := by
  have ha := hb.self_of_nhds
  have h₁ := reaction hk hu hv hf₀ hd₀ hd₁ hL hrm ha hm
  have h₂ := time_bound (F := F) hk ht hf.eqn.1 hd hm ha hp
  have h₃ := lap_bound hk (F.complete t ht.le) hf.reg hm hb
  rw [← hf.eqn.2] at hf₁
  change -(f t x)^2 / 2 ≤ deriv (fun s => f s x) t -
    laplacian (leviCivitaConnection (gₜ)) (gₜ) (f t) x at hf₁
  have h₄ := mul_le_mul_of_nonneg_right hf₁
    (show 0 ≤ overlap (gₜ) J u v by unfold overlap; positivity)
  dsimp only at h₂
  linarith only [h₁,h₂,h₃,h₄]

end AncientKRF.Paper.Orthogonal
end
