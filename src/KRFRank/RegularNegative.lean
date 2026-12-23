import KRFRank.LiftedQuadratic

/-! # Uniform strict decrease for the drifted regular frame -/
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

theorem regular_negative (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hn : gradFun G f (γ 0) ≠ 0) (hv : Vγ 0 = σ • gradFun G f (γ 0))
    (hσ : 0 < σ * (f (γ 0) - b)) (hδ : 0 ≤ δ)
    (H : ReducedFrame G f A p b δ (γ 0) (fun i => L i 0))
    (hL : ∀ i, ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ (L i) s) :
    let K := liftCoeff G f b (fun i => L i 0)
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ c, c ≠ 0 →
      reducedMargin G f b δ (γ s) (driftMap L K s c) < 0 := by
  let K := liftCoeff G f b (fun i => L i 0)
  let Q := fun s => liftedQ G f b δ (driftMap L K s) K
  let U := fun (c : ι → ℝ) (s : ℝ) => combination (fun i => L i s) c
  have hU (c) : ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ (U c) s :=
    (eventually_all.mpr hL).mono fun _ h => stationary_sum_at hγ hg h c
  have he (s c) : Q s c c = liftedMargin G f b δ (γ s) (drift (U c) (K c) s) (K c) := by
    unfold Q U
    rw [liftedQ_apply,driftMap_apply]
  have hK (c) : G.inner (γ 0) (gradFun G f (γ 0)) (U c 0) = 2*K c*(f (γ 0)-b) :=
    liftCoeff_eq (right_ne_zero_of_mul hσ.ne') c
  have hd (c) : DifferentiableAt ℝ (fun s => Q s c c) 0 := by
    simp only [he]
    exact (lifted_deriv hs hγ hg (hU c) b δ (K c)).differentiableAt
  have hp (c) (hc : ‖c‖ = 1) : deriv (fun s => Q s c c) 0 < 0 := by
    simp only [he]
    exact lifted_drop hk hs hb hγ hg (hU c) hn hv hσ hδ (hK c)
      (combination_ne_zero H.orth hc) (H.bound c hc)
  dsimp only
  filter_upwards [uniform_bilinear_drop Q hd hp] with s ht
  refine reduced_of_lifted (K := K) fun c hc => (ht c hc).trans_le ?_
  rw [he,drift_start,lifted_equal (hK c)]
  exact H.bound c hc


end Soliton
end AncientKRF
end
