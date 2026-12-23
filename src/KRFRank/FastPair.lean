import KRFRank.FastMinimum

/-! # The two critical points of a fast fixed component -/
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

variable {H : FastSlice h p q r} {y : M}

variable {c : ℝ} {w z : M}

theorem RankFourPoint.fast_unique (D : RankFourPoint H x a b) (ht : a < |c|) (ht' : -b < |c|)
    (hy : gradFun G f y = 0) (hc : 0 < Module.finrank ℝ (weightSpace G y c))
    (hz : gradFun G f z = 0) (hm : z ∈ fixedComponent (action h.kahler f (2*Real.pi/|c|)) y)
    (hne : z ≠ y)
    (hw : gradFun G f w = 0) (hw' : w ∈ fixedComponent (action h.kahler f (2*Real.pi/|c|)) y)
    (hwy : w ≠ y) : w = z := by
  have hi (u v) (hu : gradFun G f u = 0)
      (hu' : u ∈ fixedComponent (action h.kahler f (2*Real.pi/|c|)) y) (huy : u ≠ y)
      (hv : v ∈ fixedComponent (action h.kahler f (2*Real.pi/|c|)) y) (hvu : v ≠ u) :
      -c*f u < -c*f v := by
    obtain ⟨_,h₁,_⟩ := D.opposite_fast ht ht' hy hc hu hu' huy
    have hs := D.fast_min (c := -c) (by rwa [abs_neg]) (by rwa [abs_neg]) hu
      (by rw [h₁]; decide)
    apply hs.2.2.2 v _ hvu
    rw [abs_neg]
    unfold fixedComponent
    rwa [← connectedComponentIn_eq hu']
  by_contra hn
  exact (hi z w hz hm hne hw' hn).not_ge (hi w z hw hw' hwy hm (Ne.symm hn)).le

theorem RankFourPoint.fast_pair (D : RankFourPoint H x a b) (ht : a < |c|) (ht' : -b < |c|)
    (hy : gradFun G f y = 0) (hc : 0 < Module.finrank ℝ (weightSpace G y c)) :
    ∃ z k, gradFun G f z = 0 ∧ c*f y < c*f z ∧
      n+2 ≤ 2*(k:ℕ) ∧ f z-f y = 2*(k:ℝ)*c ∧
      Module.finrank ℝ (weightSpace G z (-c)) = 2 ∧
      Module.finrank ℝ (weightSpace G z 0) = 0 ∧
      ∀ w, gradFun G f w = 0 →
        (w ∈ fixedComponent (action h.kahler f (2*Real.pi/|c|)) y ↔ w = y ∨ w = z) := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hc
  have hn := abs_pos.mp (D.pos.trans ht)
  obtain ⟨z,k,hm,hz,hk,he⟩ := h.sharp_step hy hv hw hn
  have hne : z ≠ y := by
    intro e
    rw [e,sub_self] at he
    have : 0 < k := by omega
    exact (mul_ne_zero (by positivity) hn) he.symm
  obtain ⟨hh,h₁,h₂⟩ := D.opposite_fast ht ht' hy hc hz hm hne
  refine ⟨z,k,hz,hh,hk,he,h₁,h₂,fun w hw' => ⟨fun hw₀ => ?_,?_⟩⟩
  · exact or_iff_not_imp_left.mpr (D.fast_unique ht ht' hy hc hz hm hne hw' hw₀)
  rintro (rfl|rfl)
  · exact fixed_mem (action_fixed h.kahler hy _)
  exact hm


end Soliton
end AncientKRF
end
