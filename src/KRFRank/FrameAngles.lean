import KRFRank.RotatingRicci

/-! # Fixed angles and a lower quadratic bound for the whole Ricci matrix -/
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


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


variable {α : ι → ℝ} {B : ι → ι → ℝ}

structure PhaseFrame (G : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M)
    (A : M ≃ₘ⟮I₁,I₁⟯ M) (p : M) (α : ι → ℝ) (σ : ℝ) (B : ι → ι → ℝ) (δ : ℝ)
    (x : M) (e : ι → Tw x) : Prop where
  mem : x ∈ fixedComponent A p
  angle : ∀ i, turns J A (α i) x (e i)
  orth : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0
  bound : ∀ c : ι → ℝ, ‖c‖ = 1 → δ + frameQuad c B ≤ σ * frameQuad c (frameRic G e)

theorem PhaseFrame.nonzero (H : PhaseFrame G J A p α σ B δ x e)
    {c : ι → ℝ} (hc : ‖c‖ = 1) : combination e c ≠ 0 := by
  intro hz
  have hh : c = 0 := by
    funext i
    have hi := congrArg (G.inner x (e i)) hz
    simpa [combination,map_sum,map_smul,smul_eq_mul,H.orth] using hi
  simp [hh] at hc

open FramePoint
local notation "FP" => FramePoint n M ι

omit [Fintype ι] [DecidableEq ι] in
theorem FramePoint.ricci_cont (G : SmoothRiemannianMetric I₁ M) :
    Continuous (fun w : FP => frameRic G w.vec) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h := (continuous_mixed (metricRicci G)).comp (pair_cont i j)
  simp only [Function.comp_def,mixedOn,formAt_apply,metricRicci_apply,
    metricRicciAt_apply_eq_ricciTensor] at h
  exact h

variable [CompactSpace M]

theorem compact_phase (hk : IsKahler G J) (hp : A p = p)
    (α : ι → ℝ) (σ : ℝ) (B : ι → ι → ℝ) (δ : ℝ) :
    IsCompact {w : FP | PhaseFrame G J A p α σ B δ w.base w.vec} := by
  let C := fixedComponent A p
  let S (i : ι) := spinSet G J A p (α i)
  let K := record ⁻¹' (C ×ˢ ((univ : Set ι).pi S))
  have hc : IsCompact K :=
    inducing.isCompact_preimage range_closed ((fixed_compact A.continuous hp).prod
      (isCompact_univ_pi (fun i => compact_spinSet hk hp (α i))))
  let O := ⋂ i : ι, ⋂ j : ι, {w : FP |
    G.inner w.base (w.vec i) (w.vec j) = if i = j then 1 else 0}
  let L := ⋂ c : ι → ℝ, ⋂ (_ : ‖c‖ = 1), {w : FP |
    δ + frameQuad c B ≤ σ * frameQuad c (frameRic G w.vec)}
  have ho : IsClosed O := isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (inner_cont G i j) continuous_const
  have hl : IsClosed L := isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.mul
      ((frameQuad c).continuous.comp (ricci_cont G)))
  have he : {w : FP | PhaseFrame G J A p α σ B δ w.base w.vec} = K ∩ (O ∩ L) := by
    ext w
    simp only [K,O,L,record,C,S,mem_ofPred_eq,mem_inter_iff,mem_iInter,
      mem_preimage,mem_prod,Set.mem_pi,mem_univ,forall_const]
    constructor
    · intro h
      refine ⟨⟨h.mem,fun i => ?_⟩,h.orth,h.bound⟩
      exact ⟨(h.orth i i).trans (ite_eq_left rfl),h.mem,h.angle i⟩
    rintro ⟨⟨hm,hi⟩,h₁,h₂⟩
    exact ⟨hm,fun i => (hi i).2.2,h₁,h₂⟩
  rw [he]
  exact hc.inter_right (ho.inter hl)

end Soliton
end AncientKRF
end
