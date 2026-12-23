import KRFRank.RegularNegative
import KRFRank.DoubleLaunch

/-! # Preservation of the reduced margin when moving through regular points -/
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

variable [CompactSpace M] [NeZero n]

theorem regular_frame {m : ℕ} (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hfix : ∀ s, action hk f t (γ s) = γ s)
    (hn : gradFun G f (γ 0) ≠ 0) (hv : Vγ 0 = σ • gradFun G f (γ 0))
    (hσ : 0 < σ * (f (γ 0) - b)) (hδ : 0 ≤ δ)
    {u : Fin m → Tw (γ 0)}
    (H : ReducedFrame G f (action hk f t) p b δ (γ 0) u) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ d : Fin m → Tw (γ s),
      ReducedFrame G f (action hk f t) p b δ (γ s) d := by
  choose L hL hL' using fun i => line_transport hk hγ (u i)
  have he : ReducedFrame G f (action hk f t) p b δ (γ 0) (fun i => L i 0) :=
    (show (fun i => L i 0) = u from funext hL).symm ▸ H
  have h₁ := regular_negative (L := L) hk hs hb hγ hg hn hv hσ hδ he
    (fun i => (hL' i).mono fun _ h => h.1)
  have h₂ : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, L i s ∈ returnSpace (action hk f t) (γ s) := by
    refine eventually_all.mpr fun i => ?_
    have hh := (turns_zero (J := J)).mpr (he.fixed i)
    exact (hh.transport hγ (action_isometry hk hs t) hfix (U := L i)
      ((hL' i).mono fun _ h => ⟨h.1,h.2.1⟩)).mono fun _ h => turns_zero.mp h
  have hr : Vγ 0 ∈ returnSpace (action hk f t) (γ 0) := by
    rw [hv]
    exact Submodule.smul_mem _ σ (grad_return hs (hfix 0))
  filter_upwards [h₁,h₂,velocity_return hk hs hγ hg hfix hr] with s hneg hl hv'
  let K := liftCoeff G f b (fun i => L i 0)
  have hx := fixed_path H.mem hγ.continuous rfl hfix s
  have hm := reduced_family hx (driftMap L K s)
    (fun c => driftSpace_mem hl hv' s (c,K c)) hneg
  rw [Module.finrank_pi,Fintype.card_fin] at hm
  obtain ⟨d,hD,_⟩ := hm
  exact ⟨d,hD⟩


end Soliton
end AncientKRF
end
