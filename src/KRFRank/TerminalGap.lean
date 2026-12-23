import KRFRank.TightSaddle

/-! # Bounds on every nonzero terminal weight and forced matching of large eigenspaces -/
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


open Finset

theorem FastSlice.terminal_gap (H : FastSlice h p q r) {y : M}
    (hx : gradFun G f x = 0) (hu : G.inner x v v = 1) (hw : Weight G x v a) (ha : a ≠ 0)
    (hy : ∀ z, a*f z ≤ a*f y)
    (hc : ∀ w c, w ≠ 0 → Weight G x w c → c = a ∨ a*c ≤ 0)
    (hab : a*b < 0) (ht : t ≠ 0)
    (hd : n < Module.finrank ℝ (weightSpace G x b) + Module.finrank ℝ (weightSpace G y t) +
      Module.finrank ℝ (weightSpace G y 0)) :
    Real.cos ((t-b)*(2*Real.pi/|a|)) = 1 ∧
    ∀ w c, w ≠ 0 → Weight G y w c → c ≠ 0 → a*c ≤ -(a^2) := by
  obtain ⟨u,l,hu₁,hl⟩ := weight_basis h.kahler h.positive x
  obtain ⟨d,k,hd₁,hk⟩ := weight_basis h.kahler h.positive y
  have hs i := hc _ _ (u.ne_zero i) (hl i)
  have he (i) : a*l i ≤ a^2 := by
    rcases hs i with hi|hi
    · rw [hi,sq]
    exact hi.trans (sq_nonneg _)
  obtain ⟨ρ,hρ⟩ := (H.end_step hx hu hw ha hy hu₁ hl he).2.2 d k hd₁ hk
  constructor
  · by_contra hn
    let B := (Finset.univ.filter fun i => l i = b).map ρ.toEmbedding
    let T := Finset.univ.filter fun i => k i = t
    let Z := Finset.univ.filter fun i => k i = 0
    have hdis : Disjoint B (T ∪ Z) := by
      apply Finset.disjoint_left.mpr
      intro j h₁ h₂
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h₁
      have hi' := (Finset.mem_filter.mp hi).2
      obtain ⟨h₃,h₄⟩ := hρ i
      rw [hi'] at h₃ h₄
      rcases Finset.mem_union.mp h₂ with he|he
      · have hh : k (ρ i) = t := (Finset.mem_filter.mp he).2
        exact hn (by rwa [hh] at h₄)
      have hh : k (ρ i) = 0 := (Finset.mem_filter.mp he).2
      rw [hh,mul_zero] at h₃
      exact h₃.not_ge hab.le
    have htz : Disjoint T Z := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      ht ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hh := card_le_univ (B ∪ (T ∪ Z))
    rw [card_union_of_disjoint hdis,card_union_of_disjoint htz,card_map,Fintype.card_fin,
      weight_count hu₁ hl,weight_count hd₁ hk,weight_count hd₁ hk,finrank_euclideanSpace_fin] at hh
    omega
  intro w c hw' hw'' hn
  obtain ⟨j,rfl⟩ := hw''.in_basis hw' hd₁ hk
  obtain ⟨i,rfl⟩ := ρ.surjective j
  obtain ⟨h₁,h₂⟩ := hρ i
  have hh := spectral_drop ha h₁ h₂
  rcases hs i with hi|hi
  · have h₀ : Real.cos (l i*(2*Real.pi/|a|)) = 1 := by
      rw [hi]
      exact (angle_at_period (abs_pos.mpr ha) (.inr rfl)).1
    have ht' := (Newton.paired_phase h₂).mp h₀
    have hs' : a*k (ρ i) < 0 := by
      have hn' : a*k (ρ i) ≠ 0 := mul_ne_zero ha hn
      rw [hi] at hh
      exact lt_of_le_of_ne (by linarith only [hh]) hn'
    have hb' := mul_le_mul_of_nonneg_left (speed_bound (abs_pos.mpr ha) hn ht') (abs_nonneg a)
    rw [← abs_mul,← abs_mul,abs_of_nonneg (mul_self_nonneg a),abs_of_neg hs'] at hb'
    linarith only [hb']
  linarith only [hi,hh]


end Soliton
end AncientKRF
end
