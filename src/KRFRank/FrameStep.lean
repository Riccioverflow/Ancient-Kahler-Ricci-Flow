import KRFRank.FrameRise

/-! # A simultaneous step into a strict Hessian cone -/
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
local notation "D" => mfderiv Iᵣ I₁ γ 0 (1:ℝ)

variable [CompactSpace M] [NeZero n]

theorem SignedFrame.along {d : ℝ} (hk : IsKahler G J)
    (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hfix : ∀ s, action hk f t (γ s) = γ s)
    (hn : gradFun G f (γ 0) ≠ 0) (hσ : σ ≠ 0)
    (hd : D = (-σ) • gradFun G f (γ 0))
    (H : SignedFrame G f (action hk f t) p σ d (γ 0) (fun i => L i 0))
    (hL : ∀ i, ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ (L i) s ∧
      Stationary G γ (fun s => J (γ s) (L i s)) s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), -σ * f (γ 0) < -σ * f (γ s) ∧
      ∃ δ > d, SignedFrame G f (action hk f t) p σ δ (γ s) (fun i => L i s) := by
  have h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, L i s ∈ returnSpace (action hk f t) (γ s) := by
    refine eventually_all.mpr fun i => ?_
    have h₀ : turns J (action hk f t) 0 (γ 0) (L i 0) := turns_zero.mpr (H.fixed i)
    exact (h₀.transport hγ (action_isometry hk hs t) hfix (U := L i) (hL i)).mono
      fun _ ht => turns_zero.mp ht
  have h₂ : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j,
      G.inner (γ s) (L i s) (L j s) = if i = j then 1 else 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (stationary_inner hγ ((hL i).mono fun _ h => h.1)
      ((hL j).mono fun _ h => h.1)).mono fun _ he => he.trans (H.orth i j)
  have h₃ := signed_rise hk hs hb hγ hg hn hσ hd (L := L)
    (fun i => (hL i).self_of_nhds.1) (fun _ hc => H.nonzero hc)
  have h₄ : ∀ᶠ s in 𝓝[>] (0:ℝ), -σ * f (γ 0) < -σ * f (γ s) := by
    apply right_rise (potential_deriv G f hγ 0)
    unfold slopeOn velocity
    rw [hd,map_smul,smul_eq_mul,← mul_assoc,← sq]
    exact mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hσ)) (G.pos _ _ hn)
  filter_upwards [h₁,h₂.filter_mono nhdsWithin_le_nhds,h₃,h₄] with s hs₁ hs₂ hs₃ hs₄
  let Q := frameHess G f (fun i => L i s)
  have hc : Continuous (fun c => σ * frameQuad c Q - d) :=
    (continuous_const.mul (frameQuad_continuous.comp
      (continuous_const.prodMk continuous_id))).sub continuous_const
  have hp (c) (hc : ‖c‖ = 1) : 0 < σ * frameQuad c Q - d := by
    apply sub_pos.mpr
    apply lt_of_le_of_lt _ (hs₃ c hc)
    rw [frameHess_quad]
    exact H.sign c hc
  obtain ⟨ε,hε,he⟩ := coefficient_margin hc hp
  refine ⟨hs₄,d+ε,lt_add_of_pos_right _ hε, fixed_path H.mem hγ.continuous rfl hfix s,
    hs₁,hs₂,fun c hc => ?_⟩
  rw [← frameHess_quad,add_comm]
  exact le_sub_iff_add_le.mp (he c hc)

end Soliton
end AncientKRF
end
