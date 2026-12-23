import KRFRank.LargeSaddle

/-! # At most one critical value can carry a degenerate point in complex dimension three -/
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


variable {x y : M}

theorem FastSlice.nullity_at_six (H : FastSlice h p q r) (hn : n = 6)
    (hx : gradFun G f x = 0) :
    Module.finrank ℝ (weightSpace G x 0) = 0 ∨
      (Module.finrank ℝ (weightSpace G x 0) = 2 ∧ f p < f x ∧ f x < f q) := by
  obtain ⟨hd,he⟩ := H.nullity_six hn
  rcases (H.range x).1.eq_or_lt with hp|hp
  · exact .inl ((H.extreme_rank (x := p) (.inl fun v => (H.range v).1) hp.symm 0).trans hd)
  rcases (H.range x).2.eq_or_lt with hq|hq
  · exact .inl ((H.extreme_rank (x := q) (.inr fun v => (H.range v).2) hq 0).trans he)
  have hl := H.three_level_bound hx hp hq
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler x 0
  by_cases he' : Module.finrank ℝ (weightSpace G x 0) = 0
  · exact .inl he'
  exact .inr ⟨by omega,hp,hq⟩

theorem FastSlice.single_exception_six (H : FastSlice h p q r) (hn : n = 6) :
    ∃ x, gradFun G f x = 0 ∧ f p < f x ∧ f x < f q ∧
      (∀ y, gradFun G f y = 0 → f y ≠ f x → Module.finrank ℝ (weightSpace G y 0) = 0) ∧
      (∀ y, gradFun G f y = 0 → Module.finrank ℝ (weightSpace G y 0) ≤ 2) := by
  have hb (y) (hy : gradFun G f y = 0) : Module.finrank ℝ (weightSpace G y 0) ≤ 2 :=
    (H.nullity_at_six hn hy).elim (fun e => e.trans_le (by decide)) fun h => h.1.le
  by_cases he : ∃ x, gradFun G f x = 0 ∧ Module.finrank ℝ (weightSpace G x 0) ≠ 0
  · obtain ⟨x,hx,hz⟩ := he
    obtain ⟨hd,hp,hq⟩ := (H.nullity_at_six hn hx).resolve_left hz
    refine ⟨x,hx,hp,hq,?_,hb⟩
    intro y hy hne
    rcases H.nullity_at_six hn hy with h₀|⟨h₀,hy₁,hy₂⟩
    · exact h₀
    exact (hne (H.large_unique hn.ge hx hp hq hy hy₁ hy₂ (by omega) (by omega))).elim
  obtain ⟨x,hx,hp,hq⟩ := H.interior_critical
  push Not at he
  exact ⟨x,hx,hp,hq,fun y hy _ => he y hy,hb⟩

theorem FastSlice.isolated_saddle_six (H : FastSlice h p q r) (hn : n = 6) :
    ∃ y, gradFun G f y = 0 ∧ f p < f y ∧ f y < f q ∧ isolated G f y := by
  obtain ⟨x,hx,hp,hq,hi,_⟩ := H.single_exception_six hn
  obtain ⟨y,hy,hl,hu,hne⟩ := H.not_three hx hp hq
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  exact ⟨y,hy,hl,hu,hy,(isolated_iff_kernel hc h.kahler h.soliton hy).mpr
    (weight_zero_of_rank (hi y hy hne))⟩


end Soliton
end AncientKRF
end
