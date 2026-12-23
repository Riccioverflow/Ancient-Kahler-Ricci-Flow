import KRFRank.DriftSpace

/-! # Uniform negativity on the enlarged space near a critical point -/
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

theorem initial_negative (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hz : gradFun G f (γ 0) = 0) (hw : Weight G (γ 0) (Vγ 0) a)
    (hv : G.inner (γ 0) (Vγ 0) (Vγ 0) = 1) (ha : 0 < σ*a)
    (hL : ∀ i, ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ (L i) s)
    (he : ∀ i j, G.inner (γ 0) (L i 0) (L j 0) = if i = j then 1 else 0)
    (ho : ∀ i, G.inner (γ 0) (Vγ 0) (L i 0) = 0)
    (h₀ : ∀ c : ι → ℝ, let u := combination (fun i => L i 0) c
      σ * hessFun G f (γ 0) u u ≤ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), σ * f (γ 0) < σ * f (γ s) →
      ∀ z, z ≠ 0 → reducedHess G f (f (γ 0)) (γ s)
        (driftSpace (fun i => L i s) (Vγ s) s z) < 0 := by
  have hV : ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ Vγ s :=
    Eventually.of_forall fun s => velocity_stationary hγ hg s
  have h₁ := critical_directions hk hs hb hγ hg hz hw hv ha
  have h₂ : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j,
      G.inner (γ s) (L i s) (L j s) = if i = j then 1 else 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (stationary_inner hγ (hL i) (hL j)).mono fun _ hh => hh.trans (he i j)
  have h₃ := (stationary_inner hγ hV hV).mono fun _ hh => hh.trans hv
  have h₄ : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, G.inner (γ s) (Vγ s) (L i s) = 0 :=
    eventually_all.mpr fun i => (stationary_inner hγ hV (hL i)).mono fun _ hh => hh.trans (ho i)
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₁.and
    (((h₂.and (h₃.and h₄)).and (eventually_all.mpr hL)).filter_mono nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  intro hf
  have hd := fun s (hs : s ∈ Ioo (0:ℝ) t) =>
    hh (show s ∈ Ioo (0:ℝ) ε from ⟨hs.1,hs.2.trans ht.2⟩)
  refine driftSpace_negative (L := L) hs hγ hg hz ht.1 hf (fun s h => (hd s h).1) ?_
    (fun s h => (hd s h).2.1) h₀
  intro s h
  rcases h.1.eq_or_lt with h' | h'
  · subst s; exact fun i => (hL i).self_of_nhds
  exact (hh (show s ∈ Ioo (0:ℝ) ε from ⟨h',h.2.trans_lt ht.2⟩)).2.2


end Soliton
end AncientKRF
end
