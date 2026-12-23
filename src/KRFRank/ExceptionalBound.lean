import KRFRank.ExceptionalPhase
import KRFRank.IsolatedExtreme

/-! # Comparing the exceptional weights along a fixed component -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}


theorem StrictShrinker.exceptional_bound (h : StrictShrinker G J f)
    (hm : n = 2*(m+1)) (hv : 1 < m)
    (hx : gradFun G f x = 0) (hp : gradFun G f p = 0)
    (ha : Module.finrank ℝ (weightSpace G x a) = 2*m)
    (hr : Module.finrank ℝ (weightSpace G p r) = 2*m)
    (hw : Weight G x v b) (h₁ : v ≠ 0) (hb : b ≠ 0) (hne : b ≠ a)
    {w : Tw p} (ht : Weight G p w t) (h₂ : w ≠ 0) (hz : t ≠ 0) (ht' : t ≠ r)
    (hc : p ∈ fixedComponent (action h.kahler f (2*Real.pi/|b|)) x) : |b| ≤ |t| := by
  obtain ⟨e,c,he,he'⟩ := weight_basis h.kahler h.positive x
  obtain ⟨u,d,hu,hu'⟩ := weight_basis h.kahler h.positive p
  obtain ⟨i,hi⟩ := hw.in_basis h₁ he he'
  obtain ⟨j,hj⟩ := ht.in_basis h₂ hu hu'
  obtain ⟨ρ,hρ⟩ := weight_matching h.soliton hx hp hc he he' hu hu'
  apply speed_bound (abs_pos.mpr hb) hz
  have hi' : Real.cos (c i * (2*Real.pi/|b|)) = 1 := by
    rw [hi]
    exact (angle_at_period (abs_pos.mpr hb) (.inr rfl)).1
  have hl := (paired_spectrum h.kahler he he').transfer (paired_spectrum h.kahler hu hu')
    ((Fintype.card_fin _).trans (finrank_euclideanSpace_fin.trans hm)) hv
    ((weight_count he he' a).trans ha) ((weight_count hu hu' r).trans hr)
    (show c i ≠ a by rwa [hi]) (show d j ≠ r by rwa [hj]) ρ hρ hi'
  rwa [hj] at hl


end Soliton
end AncientKRF
end
