import KRFRank.FrameAngles
import KRFRank.RotatingRise

/-! # Transporting an entire frame and strictly improving its quadratic bound -/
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

theorem PhaseFrame.along {d : ℝ} (hk : IsKahler G J)
    (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hfix : ∀ s, action hk f t (γ s) = γ s)
    (hi : improving G f σ (γ 0) D)
    (H : PhaseFrame G J (action hk f t) p α σ B d (γ 0) (fun i => L i 0))
    (hL : ∀ i, ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ (L i) s ∧
      Stationary G γ (fun s => J (γ s) (L i s)) s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), σ * f (γ 0) < σ * f (γ s) ∧
      ∃ δ > d, PhaseFrame G J (action hk f t) p α σ B δ (γ s) (fun i => L i s) := by
  have h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, turns J (action hk f t) (α i) (γ s) (L i s) :=
    eventually_all.mpr fun i => (H.angle i).transport hγ (action_isometry hk hs t)
      hfix (U := L i) (hL i)
  have h₂ : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j,
      G.inner (γ s) (L i s) (L j s) = if i = j then 1 else 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (stationary_inner hγ ((hL i).mono fun _ h => h.1)
      ((hL j).mono fun _ h => h.1)).mono fun _ he => he.trans (H.orth i j)
  have h₃ := hi.quadratic hk hs hb hγ hg (L := L)
    (fun i => (hL i).mono fun _ h => h.1) (fun _ hc => H.nonzero hc)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h₄ := (hi.along hk hs hb hγ hg (U := L i) ((H.orth i i).trans (ite_eq_left rfl))
    ((hL i).mono fun _ h => h.1)).1
  filter_upwards [h₁,h₂.filter_mono nhdsWithin_le_nhds,h₃,h₄] with s hs₁ hs₂ hs₃ hs₄
  let Q := frameRic G (fun i => L i s)
  have hc : Continuous (fun c => σ * frameQuad c Q - (d + frameQuad c B)) :=
    (continuous_const.mul (frameQuad_continuous.comp
      (continuous_const.prodMk continuous_id))).sub
      (continuous_const.add (frameQuad_continuous.comp (continuous_const.prodMk continuous_id)))
  have hp (c) (hc : ‖c‖ = 1) : 0 < σ * frameQuad c Q - (d + frameQuad c B) :=
    sub_pos.mpr ((H.bound c hc).trans_lt (hs₃ c hc))
  obtain ⟨ε,hε,he⟩ := coefficient_margin hc hp
  refine ⟨hs₄,d+ε,lt_add_of_pos_right _ hε,fixed_path H.mem hγ.continuous rfl hfix s,
    hs₁,hs₂,fun c hc => ?_⟩
  rw [add_comm d,add_assoc]
  exact le_sub_iff_add_le.mp (he c hc)

end Soliton
end AncientKRF
end
