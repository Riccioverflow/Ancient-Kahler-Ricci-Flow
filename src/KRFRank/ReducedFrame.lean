import KRFRank.CriticalDirections

/-! # Compact families with a strictly negative reduced Hessian -/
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


open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "Vγ" => velocity (I := I₁) γ
variable {k : ℝ}

def reducedMargin (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (b δ : ℝ)
    (x : M) (v : Tw x) : ℝ := reducedHess G f b x v + δ * G.inner x v v

structure ReducedFrame (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯)
    (A : M ≃ₘ⟮I₁,I₁⟯ M) (p : M) (b δ : ℝ) (x : M) (e : ι → Tw x) : Prop where
  mem : x ∈ fixedComponent A p
  fixed : ∀ i, e i ∈ returnSpace A x
  orth : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0
  bound : ∀ c : ι → ℝ, ‖c‖ = 1 → reducedMargin G f b δ x (combination e c) ≤ 0

open FramePoint
local notation "FP" => FramePoint n M ι

omit [DecidableEq ι] in
theorem FramePoint.reduced_cont (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯)
    (b : ℝ) (c : ι → ℝ) :
    Continuous (fun w : FP => reducedHess G f b w.base (combination w.vec c)) := by
  have hh : Continuous (fun w : FP => G.inner w.base (gradFun G f w.base)
      (combination w.vec c)) := by
    simp only [combination,map_sum,map_smul,smul_eq_mul]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((readField_continuous G (gradG G f)).comp (vec_cont i))
  unfold reducedHess
  simp_rw [← frameHess_quad]
  exact ((f.contMDiff.continuous.comp base_cont).sub continuous_const |>.mul
    ((frameQuad c).continuous.comp (hessian_cont G f))).sub ((hh.pow 2).div_const 2)

variable [CompactSpace M]

theorem compact_reduced (hk : IsKahler G J) (hp : A p = p)
    (f : C^∞⟮I₁,M;ℝ⟯) (b δ : ℝ) :
    IsCompact {w : FP | ReducedFrame G f A p b δ w.base w.vec} := by
  let C := fixedComponent A p
  let S := spinSet G J A p 0
  let B := record ⁻¹' (C ×ˢ ((univ : Set ι).pi (fun _ => S)))
  have hc : IsCompact B :=
    inducing.isCompact_preimage range_closed ((fixed_compact A.continuous hp).prod
      (isCompact_univ_pi (fun _ => compact_spinSet hk hp 0)))
  let O := ⋂ i : ι, ⋂ j : ι, {w : FP |
    G.inner w.base (w.vec i) (w.vec j) = if i = j then 1 else 0}
  let L := ⋂ c : ι → ℝ, ⋂ (_ : ‖c‖ = 1), {w : FP |
    reducedHess G f b w.base (combination w.vec c) + δ * ∑ i, (c i)^2 ≤ 0}
  have ho : IsClosed O := isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (inner_cont G i j) continuous_const
  have hl : IsClosed L := isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_le ((reduced_cont G f b c).add continuous_const) continuous_const
  have he : {w : FP | ReducedFrame G f A p b δ w.base w.vec} = B ∩ (O ∩ L) := by
    ext w
    simp only [B,O,L,record,C,S,mem_ofPred_eq,mem_inter_iff,mem_iInter,
      mem_preimage,mem_prod,Set.mem_pi,mem_univ,forall_const]
    constructor
    · intro h
      refine ⟨⟨h.mem,fun i => ?_⟩,h.orth,fun c hh => ?_⟩
      · exact ⟨(h.orth i i).trans (ite_eq_left rfl),h.mem,turns_zero.mpr (h.fixed i)⟩
      rw [← combination_inner h.orth]
      exact h.bound c hh
    rintro ⟨⟨hm,hi⟩,h₁,h₂⟩
    refine ⟨hm,fun i => turns_zero.mp (hi i).2.2,h₁,fun c hh => ?_⟩
    rw [reducedMargin,combination_inner h₁]
    exact h₂ c hh
  rw [he]
  exact hc.inter_right (ho.inter hl)

end Soliton
end AncientKRF
end
