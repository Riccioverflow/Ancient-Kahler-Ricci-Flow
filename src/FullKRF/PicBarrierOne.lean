import FullKRF.PicBarrierTest
import FullKRF.PicMixedJet
import KRFRank.ContactAlong

/-! # The covector terms of a horizontal first and second derivative -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}


open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {γ : ℝ → M} {P Q U V : ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "v₀" => mfderiv Iᵣ Iₙ γ 0 (1:ℝ)

omit [SigmaCompactSpace M]
theorem stationary_second_one (A : TF₁)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    (V : Fin 1 → ∀ t, TangentSpace Iₙ (γ t)) (hV : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, Stationary G γ (V i) s) :
    AtSecond (fun s => A (γ s) (fun i => V i s))
      (metricNabla0S G (metricNabla0S G A) (γ 0)
        (metricTraceInput (I := Iₙ) v₀ v₀ (fun i => V i 0))) := by
  let D := fun s : ℝ => mfderiv Iᵣ Iₙ γ s (1:ℝ)
  have hd : Stationary G γ D 0 := by
    have hv : Coordinates.IsSmoothVariation (I := Iₙ) (fun _ => γ) :=
      ((hγ.of_le (by decide : ((8:ℕ) : WithTop ℕ∞) ≤ ∞)).comp contMDiff_snd)
    exact ⟨FirstVariation.velocityField_chartRep_differentiableAt (I := Iₙ) (fun _ => γ) hv 0,
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two G γ 0
        (hγ.contMDiffAt.of_le (by decide)) (hgeo 0)⟩
  let W : Fin 2 → ∀ t, TangentSpace Iₙ (γ t) := Fin.cons D V
  have hw (i) : Stationary G γ (W i) 0 := by
    cases i using Fin.cases with
    | zero => exact hd
    | succ j => exact hV.self_of_nhds j
  have he (s : ℝ) : (fun i => W i s) = Fin.cons (D s) (fun i => V i s) := by
    funext i
    cases i using Fin.cases <;> rfl
  have hh : metricTraceInput (I := Iₙ) (D 0) (D 0) (fun i => V i 0) =
      Fin.cons (D 0) (fun i => W i 0) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨fun s => metricNabla0S G A (γ s) (fun i => W i s),?_,?_⟩
  · filter_upwards [hV] with s hs
    rw [he]
    exact stationary_derivative A hγ V hs
  change HasDerivAt _ (metricNabla0S G (metricNabla0S G A) (γ 0)
    (metricTraceInput (I := Iₙ) (D 0) (D 0) (fun i => V i 0))) 0
  rw [hh]
  exact stationary_derivative (metricNabla0S G A) hγ W hw


def hessOne (G : SmoothRiemannianMetric Iₙ M) (A : TF₁) (x : M)
    (w u : TangentSpace Iₙ x) :=
  metricNabla0S G (metricNabla0S G A) x (metricTraceInput (I := Iₙ) w w (fun _ => u))

def hess (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (f : Fn) (u v : Cx) (w : Tx) :=
  hessOne G (B 0) x w u.1 + hessOne G (B 1) x w u.2 +
    hessOne G (B 2) x w v.1 + hessOne G (B 3) x w v.2 -
    G.inner x (leviCivitaConnection G (gradientFun G f) x w) w

theorem second_one (A : TF₁) (hγ : ContMDiff Iᵣ Iₙ ∞ γ)
    (hgeo : IsGeodesic (I := Iₙ) G γ) (hp : fixed G γ P) :
    AtSecond (fun s => readOne A (γ s) (P s)) (hessOne G A (γ 0) v₀ (P 0)) :=
  stationary_second_one A hγ hgeo (fun _ => P) (hp.mono fun _ h _ => h)

theorem first_one (A : TF₁) (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hp : fixed G γ P) :
    HasDerivAt (fun s => readOne A (γ s) (P s))
      (metricNabla0S G A (γ 0) (vec2 v₀ (P 0))) 0 := by
  have he : vec2 (I := Iₙ) v₀ (P 0) = Fin.cons v₀ (fun _ => P 0) := by
    funext i; fin_cases i <;> rfl
  rw [he]
  exact stationary_derivative A hγ (fun _ => P) (fun _ => hp.self_of_nhds)

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
