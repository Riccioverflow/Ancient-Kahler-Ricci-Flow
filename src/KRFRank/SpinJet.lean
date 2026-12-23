import KRFRank.SpinSet
import KRFRank.RightIncrease

/-! # First and second parallel variations of Ricci on a geodesic -/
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
    {κ : ℝ}
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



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



open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U : ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "D" => mfderiv Iᵣ I₁ γ 0 (1:ℝ)

theorem ricci_jet (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hU : ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ U s) :
    HasDerivAt (fun s => ricciTensor G (γ s) (U s) (U s))
      (dRic G (γ 0) D (U 0) (U 0)) 0 ∧
    AtSecond (fun s => ricciTensor G (γ s) (U s) (U s))
      (metricNabla0S G (metricNabla0S G (metricRicci G)) (γ 0) (vec4 D D (U 0) (U 0))) := by
  let L : Fin 2 → ∀ t, TangentSpace I₁ (γ t) := fun _ => U
  have hl : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, Stationary G γ (L i) s :=
    hU.mono (fun _ hs _ => hs)
  have d := stationary_second_two (metricRicci G) hγ hg L hl
  have c := stationary_derivative (metricRicci G) hγ L hl.self_of_nhds
  have hv (t) : (fun i => L i t) = vec2 (I := I₁) (U t) (U t) := by
    funext i; fin_cases i <;> rfl
  have hv' : metricTraceInput (I := I₁) D D (vec2 (U 0) (U 0)) =
      vec4 (I := I₁) D D (U 0) (U 0) := by
    funext i; fin_cases i <;> rfl
  have hc : Fin.cons D (vec2 (I := I₁) (U 0) (U 0)) = vec3 (I := I₁) D (U 0) (U 0) := by
    funext i; fin_cases i <;> rfl
  simp only [hv,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor,hv',hc] at d c
  exact ⟨c,d⟩

theorem turns.transport (hγ : ContMDiff Iᵣ I₁ ∞ γ)
    (ha : ∀ x v w, G.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = G.inner x v w)
    (hh : ∀ s, A (γ s) = γ s) (ht : turns J A θ (γ 0) (U 0))
    (hU : ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ U s ∧
      Stationary G γ (fun s => J (γ s) (U s)) s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), turns J A θ (γ s) (U s) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Ioo_mem_nhdsGT hε] with t h
  have hsub : Icc 0 t ⊆ Metric.ball (0:ℝ) ε := by
    intro z hz
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
    exact hz.2.trans_lt h.2
  have h₁ : ParallelSegment G γ U t := fun _ hz => (he (hsub hz)).1
  have h₂ : ParallelSegment G γ (fun s => J (γ s) (U s)) t := fun _ hz => (he (hsub hz)).2
  exact h₁.turn h₂ hγ ha hh ht (right_mem_Icc.mpr h.1.le)

end Soliton
end AncientKRF
end
