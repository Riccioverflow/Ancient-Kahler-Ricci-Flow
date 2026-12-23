import KRFRank.AxisSides

/-! # The other saddles for repeated fastest weights have a common period -/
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
open Newton
variable {c d k l s : ℝ}
variable {P Q z : M} {L B : ℝ}

theorem RepeatedEnds.distinguished (D : RepeatedEnds H P Q σ a c) (ho : c < a) :
    ∃ x s, gradFun G f x = 0 ∧ x ≠ P ∧ x ≠ Q ∧
      Triple G x (σ*(-a)) (σ*c) (σ*s) ∧ (s = c ∨ s = c-a) ∧
      ∀ y, gradFun G f y = 0 → y ≠ P → y ≠ Q → y ≠ x →
        ∃ t, SymmetricSaddle G y t ∧ CriticalPeriod G f t := by
  have E := D.axis
  have ha := D.left
  have hc := D.right
  have he := D.total
  rcases E.large_launch ha hc he ho (.inr rfl) (D.fast ho).1 with
    ⟨_,h₀⟩|⟨x,s,hx,hp,hq,_,X,h₀⟩
  · exact (D.missing ho h₀).elim
  have hs : s = c ∨ s = c-a := by
    rcases h₀ with h|⟨_,h⟩
    · exact .inl (by linarith only [he,h])
    exact .inr (by linarith only [he,h])
  have hl : -a ≤ s := by rcases hs with h|h <;> linarith only [h,hc,ha]
  have hu : s ≤ c := by rcases hs with h|h <;> linarith only [h,ha]
  refine ⟨x,s,hx,hp,hq,X,hs,?_⟩
  intro y hy hy₁ hy₂ hy'
  rcases D.saddle hy hy₁ hy₂ with Y|Y|Y
  · exact Y
  · have H' : Real.cos (s*(2*Real.pi/c)) = 1 → 0 ≤ s := by
      rcases hs with e|e
      · exact fun _ => e.symm ▸ hc.le
      intro ht
      apply False.elim
      apply Y.avoid
      have hret := (angle_at_period hc (.inr (abs_of_pos hc))).1
      have h₁ := cos_turn_diff (s := r) hret
      have h₂ := cos_turn_diff (s := r-c) hret
      rw [← h₁,← h₂,show r-c-c = -s by linarith only [he,e],neg_mul,Real.cos_neg,ht]
    exact (hy' ((E.forward hx hp X ha hc he hu Y.avoid H').unique Y)).elim
  exact (hy' ((E.backward hx hq X ha hc ho hl hu).unique Y)).elim


end Soliton
end AncientKRF
end
