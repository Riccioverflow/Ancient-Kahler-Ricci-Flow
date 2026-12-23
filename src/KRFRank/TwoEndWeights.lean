import KRFRank.RankFourSeparate

/-! # A one-sided critical point is determined in value by the two terminal weights -/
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


variable {y : M}

omit [NeZero n] [CompactSpace M] [ConnectedSpace M] in
theorem StrictShrinker.two_end (h : StrictShrinker G J f)
    (he : r ≠ a) (hd : Module.finrank ℝ (weightSpace G x r) +
      Module.finrank ℝ (weightSpace G x a) = n) :
    ∀ w c, w ≠ 0 → Weight G x w c → c = r ∨ c = a := by
  obtain ⟨u,k,hu,hk⟩ := weight_basis h.kahler h.positive x
  let S := fun c => Finset.univ.filter fun i => k i = c
  have hs : Disjoint (S r) (S a) := Finset.disjoint_left.mpr fun _ hi hj =>
    he ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have hh : S r ∪ S a = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hs]
    unfold S
    rw [weight_count hu hk,weight_count hu hk,Fintype.card_fin,finrank_euclideanSpace_fin,hd]
  intro w c hw hc
  obtain ⟨i,rfl⟩ := hc.in_basis hw hu hk
  have hm : i ∈ S r ∪ S a := hh.symm ▸ Finset.mem_univ i
  simpa only [S,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] using hm

theorem StrictShrinker.two_end_level (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0) (hq : gradFun G f q = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) (ht : 0 < t)
    (he : r ≠ -a) (hd : Module.finrank ℝ (weightSpace G q r) +
      Module.finrank ℝ (weightSpace G q (-a)) = n)
    (h₀ : p ∈ fixedComponent (action h.kahler f (2*Real.pi/|r|)) q)
    (h₁ : q ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x)
    (h₂ : p ∈ fixedComponent (action h.kahler f (2*Real.pi/|b|)) x)
    (h₃ : q ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y)
    (h₄ : ∀ w c, w ≠ 0 → Weight G x w c → σ*c < 0 → c = b)
    (hl : σ*f p < σ*f y) (hu : σ*f y < σ*f q)
    (hs : ReturnSign G y (2*Real.pi/t) σ) : f y = f x := by
  have hn : σ ≠ 0 := by intro hz; rw [hz,zero_mul,zero_mul] at hl; exact lt_irrefl _ hl
  have hp : p ∉ fixedComponent (action h.kahler f (2*Real.pi/t)) y :=
    fun hp => hl.not_ge (hs.bound h hn hy hp)
  obtain ⟨w,c,_,hw,hc,_,_,ht',_⟩ := h.fixed_step ht hq
    (fixed_flip (action_fixed h.kahler hy _) h₃) (σ := -σ) (by simpa only [neg_mul,neg_lt_neg_iff] using hu)
  have hc' : c = -a := by
    refine (h.two_end he hd _ _ (unit_nonzero hw) hc).resolve_left ?_
    intro e
    rw [e] at ht'
    apply hp
    unfold fixedComponent
    rw [connectedComponentIn_eq h₃]
    exact h.fixed_lift hq ht hr ht' h₀
  have hm : x ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y := by
    rw [hc',neg_mul,Real.cos_neg] at ht'
    unfold fixedComponent
    rw [connectedComponentIn_eq h₃]
    exact h.fixed_lift hq ht ha ht' (fixed_flip (action_fixed h.kahler hx _) h₁)
  have hx' : ReturnSign G x (2*Real.pi/t) σ := by
    intro u d hne hu' hd'
    by_contra! hlt
    rw [h₄ u d hne hu' hlt] at hd'
    apply hp
    unfold fixedComponent
    rw [connectedComponentIn_eq hm]
    exact h.fixed_lift hx ht hb hd' h₂
  exact mul_left_cancel₀ hn (le_antisymm (hs.bound h hn hy hm)
    (hx'.bound h hn hx (fixed_flip (action_fixed h.kahler hy _) hm)))


end Soliton
end AncientKRF
end
