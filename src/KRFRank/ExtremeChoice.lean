import KRFRank.ExtremeSpectrum

/-! # Arbitrary pairs of global extrema serve as the ends of the fast slice -/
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


variable [ConnectedSpace M] {y z : M}

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem weight_rank_pos (hv : G.inner x v v = 1) (hw : Weight G x v a) :
    0 < Module.finrank ℝ (weightSpace G x a) := by
  have hn : Nontrivial (weightSpace G x a) :=
    ⟨⟨⟨v,weight_mem.mpr hw⟩,0,fun he => unit_nonzero hv (congrArg Subtype.val he)⟩⟩
  exact Module.finrank_pos

theorem FastSlice.rebase (H : FastSlice h p q r) (hy : f y = f p) (hz : f z = f q) :
    FastSlice h y z r := by
  have hL : ∀ x, f p ≤ f x := fun x => (H.range x).1
  have hR : ∀ x, f x ≤ f q := fun x => (H.range x).2
  have hp := h.extreme_component (.inl hL) hy (2*Real.pi/r)
  have hq := h.extreme_component (.inr hR) hz (2*Real.pi/r)
  have hc : fixedComponent (action h.kahler f (2*Real.pi/r)) p =
      fixedComponent (action h.kahler f (2*Real.pi/r)) y := connectedComponentIn_eq hp
  have hc' : fixedComponent (action h.kahler f (2*Real.pi/r)) p =
      fixedComponent (action h.kahler f (2*Real.pi/r)) q := connectedComponentIn_eq H.same
  refine ⟨H.pos,H.small,H.bound,H.estimate,extreme_critical G (.inl hL) hy,
    extreme_critical G (.inr hR) hz,?_,?_,?_,?_,?_,?_⟩
  · rw [hy,hz]
    exact H.gap
  · rw [hy,hz]
    exact H.range
  · obtain ⟨v,hv,hw⟩ := H.first
    apply unit_of_weight_rank
    rw [H.extreme_rank (.inl hL) hy]
    exact weight_rank_pos hv hw
  · obtain ⟨v,hv,hw⟩ := H.last
    apply unit_of_weight_rank
    rw [H.extreme_rank (.inr hR) hz]
    exact weight_rank_pos hv hw
  · rw [← hc,hc']
    exact hq
  rw [← hc,hy,hz]
  exact H.levels

theorem FastSlice.surplus (H : FastSlice h p q r) :
    Module.finrank ℝ (weightSpace G q 0) + 2 ≤ Module.finrank ℝ (weightSpace G p r) := by
  have hl := H.oscillation
  rw [H.trace_gap] at hl
  have he := le_of_mul_le_mul_right hl H.pos
  have hh : (Module.finrank ℝ (weightSpace G q 0) : ℝ) + 2 ≤
      Module.finrank ℝ (weightSpace G p r) := by linarith only [he]
  exact_mod_cast hh

end Soliton
end AncientKRF
end
