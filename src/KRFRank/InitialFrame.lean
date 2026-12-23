import KRFRank.InitialNegative
import KRFRank.ReducedFamily

/-! # A reduced frame with one new dimension at a critical launch -/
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

theorem initial_frame (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hfix : ∀ s, action hk f t (γ s) = γ s)
    (hz : gradFun G f (γ 0) = 0) (hw : Weight G (γ 0) (Vγ 0) a)
    (hv : G.inner (γ 0) (Vγ 0) (Vγ 0) = 1) (ha : 0 < σ*a)
    (hr : Vγ 0 ∈ returnSpace (action hk f t) (γ 0))
    {u : ι → Tw (γ 0)}
    (he : ∀ i j, G.inner (γ 0) (u i) (u j) = if i = j then 1 else 0)
    (hu : ∀ i, u i ∈ returnSpace (action hk f t) (γ 0))
    (ho : ∀ i, G.inner (γ 0) (Vγ 0) (u i) = 0)
    (h₀ : ∀ c, σ * hessFun G f (γ 0) (combination u c) (combination u c) ≤ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), σ * f (γ 0) < σ * f (γ s) →
      ∃ (d : Fin (Fintype.card ι + 1) → Tw (γ s)) (ε : ℝ), 0 < ε ∧
        ReducedFrame G f (action hk f t) (γ 0) (f (γ 0)) ε (γ s) d := by
  choose L hL hL' using fun i => line_transport hk hγ (u i)
  have hu' : (fun i => L i 0) = u := funext hL
  have h₁ := initial_negative (L := L) hk hs hb hγ hg hz hw hv ha
    (fun i => (hL' i).mono fun _ h => h.1)
    (fun i j => by rw [hL,hL,he]) (fun i => by rw [hL,ho]) (by rw [hu']; exact h₀)
  have h₂ : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, L i s ∈ returnSpace (action hk f t) (γ s) := by
    refine eventually_all.mpr fun i => ?_
    have hh := (turns_zero (J := J)).mpr (show L i 0 ∈ returnSpace (action hk f t) (γ 0)
      by rw [hL]; exact hu i)
    exact (hh.transport hγ (action_isometry hk hs t) hfix (U := L i)
      ((hL' i).mono fun _ h => ⟨h.1,h.2.1⟩)).mono fun _ h => turns_zero.mp h
  filter_upwards [h₁,h₂,velocity_return hk hs hγ hg hfix hr] with s hn hl hv'
  intro hf
  have hx := fixed_path (fixed_mem (hfix 0)) hγ.continuous rfl hfix s
  have hm := reduced_family (G := G) (f := f) (b := f (γ 0)) (δ := 0) hx
    (driftSpace (fun i => L i s) (Vγ s) s) (driftSpace_mem hl hv' s)
    (fun z h => by simpa only [reducedMargin,zero_mul,add_zero] using hn hf z h)
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_self] at hm
  obtain ⟨d,hD,hD'⟩ := hm
  exact ⟨d,hD.strengthen hD'⟩


end Soliton
end AncientKRF
end
