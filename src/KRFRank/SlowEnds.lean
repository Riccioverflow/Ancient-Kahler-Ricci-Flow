import KRFRank.TopSlow

/-! # Only the two extreme levels occur in the second fixed component -/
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

variable {H : FastSlice h p q r} {S : ThreeSaddle H x a b d z e}



theorem TopSlow.excludes (D : TopSlow S t) {y : M}
    (hy : gradFun G f y = 0) (hxy : f y = f x) :
    y ∉ fixedComponent (action h.kahler f (2*Real.pi/t)) q := by
  intro hmem
  have hs : ReturnSign G y (2*Real.pi/t) (-1) := by
    intro v c hv hw hc
    rw [neg_one_mul,neg_nonneg]
    by_contra! hpos
    have ht := speed_bound D.pos hpos.ne' hc
    rw [abs_of_pos hpos] at ht
    obtain ⟨k,_,hk⟩ := unit_scale hv G
    have hw' : Weight G y (k • v) c := by rw [Weight,map_smul,hw,smul_comm]
    have hl := (H.sharp_bounds hy hk hw').2
    have hm := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ n+2 by positivity)
    linarith only [hl,hm,D.gap,hxy]
  have hq : q ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y := by
    unfold fixedComponent
    rw [← connectedComponentIn_eq hmem]
    exact fixed_mem (action_fixed h.kahler H.upper _)
  have he := hs.bound h (by norm_num) hy hq
  linarith only [he,hxy,S.upper]

theorem TopSlow.ends (D : TopSlow S t) {y : M}
    (hy : gradFun G f y = 0) (hmem : y ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) q) :
    f y = f p ∨ f y = f q := by
  rcases D.levels y hy with h₁|h₁|h₁
  · exact .inl h₁
  · exact (D.excludes hy h₁ hmem).elim
  exact .inr h₁

theorem TopSlow.same (D : TopSlow S t) :
    p ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) q := by
  obtain ⟨w,hw,hw'⟩ := D.unit
  obtain ⟨y,hy,hy',hlt,_⟩ := h.strict_gap H.upper hw hw' (neg_ne_zero.mpr D.pos.ne')
  rw [abs_neg,abs_of_pos D.pos] at hy
  have he := (D.ends hy' hy).resolve_right (by intro h₀; rw [h₀] at hlt; exact lt_irrefl _ hlt)
  have hm (z) : f y ≤ f z := he.trans_le (H.range z).1
  unfold fixedComponent
  rw [connectedComponentIn_eq hy]
  exact h.extreme_component (.inl hm) he.symm _



end Soliton
end AncientKRF
end
