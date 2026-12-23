import KRFRank.SixSelection

/-! # A single nonreturning complex direction fixes every other endpoint phase -/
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
variable {y : M}

theorem StrictShrinker.only_nonreturn (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (hm : y ∈ fixedComponent (action h.kahler f t) x)
    (hd : Module.finrank ℝ (weightSpace G x b) = 2)
    (hs : ∀ w c, w ≠ 0 → Weight G x w c → Real.cos (c*t) ≠ 1 → c = b)
    (hr : Module.finrank ℝ (weightSpace G y r) = 2)
    (ht : Real.cos (r*t) ≠ 1) :
    ∀ w c, w ≠ 0 → Weight G y w c → c ≠ r → Real.cos (c*t) = 1 := by
  obtain ⟨u,l,hu,hl⟩ := weight_basis h.kahler h.positive x
  obtain ⟨v,k,hv,hk⟩ := weight_basis h.kahler h.positive y
  obtain ⟨ρ,hρ⟩ := weight_matching h.soliton hx hy hm hu hl hv hk
  let B := (Finset.univ.filter fun i => l i = b).map ρ.toEmbedding
  let R := Finset.univ.filter fun i => k i = r
  have he (i) (hi : Real.cos (k (ρ i)*t) ≠ 1) : ρ i ∈ B :=
    mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,hs _ _ (u.ne_zero i) (hl i)
      (fun h₀ => hi ((Newton.paired_phase (hρ i)).mp h₀))⟩,rfl⟩
  have hsub : R ⊆ B := by
    intro j hj
    obtain ⟨i,rfl⟩ := ρ.surjective j
    exact he i (by rwa [(Finset.mem_filter.mp hj).2])
  have hcard : B.card ≤ R.card := by
    unfold B R
    rw [card_map,weight_count hu hl,weight_count hv hk,hd,hr]
  intro w c hw hc hne
  obtain ⟨j,rfl⟩ := hc.in_basis hw hv hk
  obtain ⟨i,rfl⟩ := ρ.surjective j
  by_contra hn
  have hr' : ρ i ∈ R := by rw [eq_of_subset_of_card_le hsub hcard]; exact he i hn
  exact hne (Finset.mem_filter.mp hr').2

theorem FastSlice.simple_fast (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q)
    (hz : Module.finrank ℝ (weightSpace G x 0)+4 = n) :
    Module.finrank ℝ (weightSpace G p 0) = 0 ∧ Module.finrank ℝ (weightSpace G q 0) = 0 ∧
    Module.finrank ℝ (weightSpace G p r) = 2 ∧ Module.finrank ℝ (weightSpace G q (-r)) = 2 ∧
    f q - f p = (n+2:ℝ)*r := by
  have h₀ := H.three_level_bound hx hp hq
  have h₁ := H.interior_rank hx hp hq
  have h₂ := H.surplus
  obtain ⟨i,hi⟩ := even_weightSpace h.kahler p r
  have hd : Module.finrank ℝ (weightSpace G p 0) = 0 := by omega
  have he : Module.finrank ℝ (weightSpace G q 0) = 0 := by omega
  have hh : Module.finrank ℝ (weightSpace G p r) = 2 := by omega
  have ht : f q - f p = (n+2:ℝ)*r := by
    rw [H.trace_gap,hh,he]
    norm_num
  refine ⟨hd,he,hh,?_,ht⟩
  rw [H.trace_gap_top,hd] at ht
  have hg := mul_right_cancel₀ H.pos.ne' ht
  have hf : (Module.finrank ℝ (weightSpace G q (-r)):ℝ) = 2 := by
    push_cast at hg
    linarith only [hg]
  exact_mod_cast hf


end Soliton
end AncientKRF
end
