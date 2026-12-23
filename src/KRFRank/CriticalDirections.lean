import KRFRank.CriticalSlope
import KRFRank.DriftDerivative

/-! # Strict Ricci variation in all directions on a punctured segment -/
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

theorem critical_directions (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hz : gradFun G f (γ 0) = 0) (hw : Weight G (γ 0) (Vγ 0) a)
    (hv : G.inner (γ 0) (Vγ 0) (Vγ 0) = 1) (ha : 0 < σ*a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v : Tw (γ t), v ≠ 0 →
      0 < σ * dRic G (γ t) (Vγ t) v v := by
  obtain ⟨d,b,hd,_⟩ := weight_basis hk hb (γ 0)
  choose L hL hL' using fun i => line_transport hk hγ (d i)
  have hl (i) := (hL' i).mono fun _ h => h.1
  have h₀ : (fun i => L i 0) = d := funext hL
  have hn (c : Fin Rk → ℝ) (hc : ‖c‖ = 1) : combination (fun i => L i 0) c ≠ 0 := by
    rw [h₀]
    intro he
    have hh : c = 0 := funext (Fintype.linearIndependent_iff.mp d.linearIndependent c he)
    simp [hh] at hc
  have h₁ := critical_slope_frame hk hs hb hγ hg hz hw hv ha (L := L) hl hn
  have h₂ : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j,
      G.inner (γ s) (L i s) (L j s) = if i = j then 1 else 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (stationary_inner hγ (hl i) (hl j)).mono fun _ he => he.trans (by rw [hL,hL,hd])
  filter_upwards [h₁,h₂.filter_mono nhdsWithin_le_nhds] with t ht ho
  intro v hv'
  obtain ⟨u,hu⟩ := orth_frame_basis (g := G) (fun i => L i t) ho
  let c := fun i => u.repr v i
  have he : combination (fun i => L i t) c = v := by
    rw [← hu]
    exact u.sum_repr v
  have hc : c ≠ 0 := by
    intro he'
    apply hv'
    rw [← he,he']
    simp [combination]
  simpa only [he] using ht c hc

end Soliton
end AncientKRF
end
