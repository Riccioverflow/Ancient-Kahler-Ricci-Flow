import FullKRF.PicBarrierTest

/-! # Continuity of the four covector evaluations and of their derivatives -/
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

open Harnack TensorNabla.Iterated
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
variable {P : Type*} [TopologicalSpace P] {p : P} {m : P → M} {τ : P → ℝ}
  {U V W Z : ∀ q, TangentSpace (𝓡 n) (m q)}

omit [SigmaCompactSpace M] [T2Space M] in
theorem read_cont (A : TF₁) (hm : Continuous m) (hu : Slot Iₙ p m U) :
    ContinuousAt (fun q => readOne A (m q) (U q)) p := by
  apply hu (fun q => readOne A (m q))
  intro X
  have hc : ContMDiff Iₙ 𝓘(ℝ,ℝ) ∞ (fun y => A y (fun _ => X y)) :=
    tensor0SField_eval_smooth_slots_contMDiffAt A (fun _ => X)
  exact (hc.continuous.comp hm).continuousAt

theorem read_rate (F : AncientFlow Iₙ M) (A : TF₁) (hτ : Continuous τ) (hm : Continuous m)
    (ht : ∀ q, τ q < 0) (hu : Slot Iₙ p m U) :
    ContinuousAt (fun q => readOne A (m q) (ricciSharp (F.S.metric (τ q)) (m q) (U q))) p := by
  let R (q : P) := ricciSharp (F.S.metric (τ q)) (m q)
  apply hu (fun q => (readOne A (m q)).comp (R q).toLinearMap)
  intro X
  have hc := (ricciSharp_family_contMDiffOn F.S F.onPast).continuousOn.comp_continuous
    (hτ.prodMk hm) (fun q => ⟨ht q,mem_univ _⟩)
  have hr : Continuous (fun q => (⟨m q,R q (X (m q))⟩ : TangentBundle Iₙ M)) :=
    hc.clm_bundle_apply (X.contMDiff.continuous.comp hm)
  exact (continuous_section_apply_base (𝕜 := ℝ) (I := Iₙ) (M := M) (P := P)
    (n := 1) m hm (fun q => A (m q)) (A.contMDiff.continuous.comp hm)
    (fun _ q => R q (X (m q))) (fun _ => hr)).continuousAt

theorem read_diff (F : AncientFlow Iₙ M) (A : TF₁) (X : SmoothField Iₙ M)
    (hτ : Continuous τ) (hm : Continuous m) (ht : ∀ q, τ q < 0) (hu : Slot Iₙ p m U) :
    ContinuousAt (fun q => metricNabla0S (F.S.metric (τ q)) A (m q)
      (vec2 (X (m q)) (U q))) p := by
  apply hu (fun q => formAt (metricNabla0S (F.S.metric (τ q)) A) (m q) (X (m q)))
  intro Y
  have hc := ((derivative_family F.onPast.smoothMetric A 1).eval_continuous
    (P := P) (τ := τ) (b := m) (v := fun i q => ![X,Y] i (m q))
    hτ ht hm (fun i => (![X,Y] i).contMDiff.continuous.comp hm)).continuousAt (x := p)
  have he (x : M) : (fun i => ![X,Y] i x) = vec2 (I := Iₙ) (X x) (Y x) := by
    funext i; fin_cases i <;> rfl
  simp only [he] at hc
  exact hc

theorem read_trace (F : AncientFlow Iₙ M) (A : TF₁)
    (hτ : Continuous τ) (hm : Continuous m) (ht : ∀ q, τ q < 0) (hu : Slot Iₙ p m U) :
    ContinuousAt (fun q => readOne (roughLap0SField (F.S.metric (τ q)) A) (m q) (U q)) p := by
  apply hu (fun q => readOne (roughLap0SField (F.S.metric (τ q)) A) (m q))
  intro X
  exact ((rough_family F.onPast.smoothMetric A).eval_continuous
    (P := P) (τ := τ) (b := m) (v := fun _ q => X (m q))
    hτ ht hm (fun _ => X.contMDiff.continuous.comp hm)).continuousAt

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
