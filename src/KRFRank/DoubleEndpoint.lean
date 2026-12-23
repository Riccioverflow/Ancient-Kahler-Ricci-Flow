import KRFRank.RegularFrame
import KRFRank.NegativeProjection

/-! # A common critical endpoint for the two frames -/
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

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "D" => mfderiv Iᵣ I₁ γ 0 (1:ℝ)

variable [CompactSpace M] [NeZero n] [Nonempty ι]

theorem PhaseFrame.regular {m : ℕ} {w : Fin m → Tw x} {ε : ℝ}
    (H : PhaseFrame G J (action hk f t) p α σ B δ x e)
    (W : ReducedFrame G f (action hk f t) p b ε x w)
    (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hn : gradFun G f x ≠ 0) (hσ : 0 < σ * (f x - b)) (hε : 0 ≤ ε) :
    ∃ (y : M) (d : ι → Tw y) (u : Fin m → Tw y), σ * f x < σ * f y ∧
      PhaseFrame G J (action hk f t) p α σ B δ y d ∧
      ReducedFrame G f (action hk f t) p b ε y u := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  have hv := Submodule.smul_mem _ σ (grad_return hs (hk := hk) (t := t) (fixed_apply H.mem))
  obtain ⟨γ,hγ,hg,hstart,hd,hfix⟩ := fixed_geodesic hc (action hk f t)
    (action_isometry hk hs t) (fixed_apply H.mem) _ (mem_returnSpace.mp hv)
  subst x
  have hv' : velocity (I := I₁) γ 0 = σ • gradFun G f (γ 0) := hd
  have hi : improving G f σ (γ 0) (mfderiv Iᵣ I₁ γ 0 (1:ℝ)) :=
    .inl ⟨hn,left_ne_zero_of_mul hσ.ne',hv'⟩
  have h₁ := H.advance hs hb hγ hg hfix hi
  have h₂ := regular_frame hk hs hb hγ hg hfix hn hv' hσ hε W
  obtain ⟨s,⟨hf,d,δ',hδ',hD⟩,u,hU⟩ := (h₁.and h₂).exists
  exact ⟨γ s,d,u,hf,⟨hD.mem,hD.angle,hD.orth,fun c h =>
    (add_le_add_left hδ'.le _).trans (hD.bound c h)⟩,hU⟩

theorem PhaseFrame.common_critical {m : ℕ} {w : Fin m → Tw x} {ε : ℝ}
    (H : PhaseFrame G J (action hk f t) p α σ B δ x e)
    (W : ReducedFrame G f (action hk f t) p b ε x w)
    (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hp : action hk f t p = p) (hσ : σ*b < σ*f x) (hε : 0 ≤ ε) :
    ∃ (y : M) (d : ι → Tw y) (u : Fin m → Tw y), σ * b < σ * f y ∧
      PhaseFrame G J (action hk f t) p α σ B δ y d ∧
      ReducedFrame G f (action hk f t) p b ε y u ∧ gradFun G f y = 0 := by
  let S := {v : FramePoint n M ι | PhaseFrame G J (action hk f t) p α σ B δ v.base v.vec}
  let T := {v : FramePoint n M (Fin m) | ReducedFrame G f (action hk f t) p b ε v.base v.vec}
  let C := FramePoint.base '' S ∩ FramePoint.base '' T
  have hc : IsCompact C := ((compact_phase hk hp α σ B δ).image FramePoint.base_cont).inter
    ((compact_reduced (ι := Fin m) hk hp f b ε).image FramePoint.base_cont)
  have hx : x ∈ C := ⟨⟨⟨x,e⟩,H,rfl⟩,⟨⟨x,w⟩,W,rfl⟩⟩
  have hf : Continuous (fun y => σ*f y) := continuous_const.mul f.contMDiff.continuous
  obtain ⟨y,hy,hy'⟩ := hc.exists_isMaxOn ⟨_,hx⟩ hf.continuousOn
  have hyf : σ*b < σ*f y := hσ.trans_le (hy' hx)
  obtain ⟨⟨⟨_,d⟩,hd,rfl⟩,⟨⟨_,u⟩,hu,he⟩⟩ := hy
  dsimp only at he
  subst_vars
  change PhaseFrame G J (action hk f t) p α σ B δ _ d at hd
  change ReducedFrame G f (action hk f t) p b ε _ u at hu
  refine ⟨_,d,u,hyf,hd,hu,?_⟩
  by_contra hn
  obtain ⟨z,d',u',hz,hD,hU⟩ := hd.regular hu hs hb hn
    (by rw [mul_sub]; exact sub_pos.mpr hyf) hε
  exact hz.not_ge (hy' (show z ∈ C from ⟨⟨⟨z,d'⟩,hD,rfl⟩,⟨⟨z,u'⟩,hU,rfl⟩⟩))


end Soliton
end AncientKRF
end
