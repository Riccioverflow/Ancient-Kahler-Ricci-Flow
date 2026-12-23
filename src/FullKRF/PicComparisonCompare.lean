import FullKRF.PicComparisonRadius

/-! # Comparison of fiber maxima at nearby basepoints -/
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

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

open Simons Simons.Reaction
open scoped RealInnerProductSpace
variable {P₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x} {c : ℝ}
local notation "e₀" => stdOrthonormalBasis ℝ Eₙ
local notation "soV" => generators (innerₗ Eₙ)
local notation "Curv" => Rigidity.Operator Eₙ

open TensorNorm DualSlice
namespace Reference
variable {C : Reference G}
local notation "Test" => Curv →L[ℝ] ℝ


open Harnack.Local
local notation "Frames" => (Fin rnk → Eₙ)
local notation "Idx" => Fin rnk
variable {Y : Type*} [TopologicalSpace Y]

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open TensorNabla TensorNorm
local notation "B₄" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 4
local notation "InChart" => (M × Frames)

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
variable {γ : ℝ → M} {V : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "v₀" => mfderiv Iᵣ Iₙ γ 0 (1:ℝ)

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open TensorNabla.Regularity
local notation "Words" => (Fin 4 → Idx)
local notation "Row" => (Words → ℝ)
local notation "Rows" => (Idx → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1)
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯


open DifferentialGeometry.Geometry.Comparison.Variation
open Barrier
variable {B : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {k H : ℝ}

local notation "std" => Module.finBasis ℝ Curv
variable {p q : (Rigidity.Operator (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ}
local notation "vec" P:max => (fun i => P (e₀ i))

variable [CompactSpace M] [NeZero n] {c₀ ε : ℝ}
theorem compare_near (hc : C.ContactProperty)
    {d R : ℝ} (hC : 0 < c₀) (hε : 0 < ε) (hCd : R ≤ c₀*d)
    (hR : ∀ z : M, ∀ v q, C.ZeroAt z v q → weight B p z v q ≤ R)
    {β : SmoothBumpFunction Iₙ x} {y : M} (hy : y ∈ (extChartAt Iₙ x).source)
    {m : M} (hb : β m = 1)
    (hl : ∀ z, TwoPlanes.chartCost β (extChartAt Iₙ x y) z ≤ d →
      z ∈ (extChartAt Iₙ x).source ∧ (β =ᶠ[𝓝 z] 1) ∧
      ∀ v, C.Matches z v → ∀ w : Eₙ,
        |diff G B z v (tangentConstInChart (I := Iₙ) x w z)| ≤ ε/2 * ‖w‖) :
    let a := ‖extChartAt Iₙ x m - extChartAt Iₙ x y‖
    C.best B p m - C.best B p y ≤ c₀*a^2 + ε*a := by
  let r := extChartAt Iₙ x y
  let a := ‖extChartAt Iₙ x m - r‖
  have hn : 0 ≤ C.best B p y := C.best_nonneg _ _ _
  have ha : 0 ≤ a := norm_nonneg _
  dsimp only
  rw [sub_le_iff_le_add]
  refine best_le (by change 0 ≤ c₀*a^2 + ε*a + _; positivity) ?_
  intro v q hv
  by_cases hpos : 0 ≤ weight B p m v q - c₀*a^2 - ε*a
  · obtain ⟨w,u,l,hq,hm⟩ := hv.cone_max B p β r c₀ ε
    have hk := hm m v q hv
    rw [chartCost_eq β hb,Real.sqrt_sq (norm_nonneg _)] at hk
    have h₀ := hpos.trans hk
    have hd : TwoPlanes.chartCost β r w ≤ d := by
      apply le_of_mul_le_mul_left _ hC
      linarith only [h₀,hCd,hR w u l hq,
        mul_nonneg hε.le (Real.sqrt_nonneg (TwoPlanes.chartCost β r w))]
    have hz := cone_zero hc hC.le hε hq hm (fun z h' => hl z (h'.trans hd))
    obtain ⟨hs,hβ,_⟩ := hl w hd
    rw [hz,Real.sqrt_zero,mul_zero,mul_zero,sub_zero,sub_zero] at hk
    rw [chartCost_eq β hβ.self_of_nhds] at hz
    have he : w = y := (extChartAt Iₙ x).injOn hs hy (by simpa [sub_eq_zero,r] using hz)
    have hle := (hq.le_best B p).trans_eq (congrArg (C.best B p) he)
    have h₁ : weight B p m v q - c₀*a^2 - ε*a ≤ C.best B p y := hk.trans hle
    change weight B p m v q ≤ c₀*a^2 + ε*a + _
    linarith only [h₁]
  change weight B p m v q ≤ c₀*a^2 + ε*a + _
  linarith only [hpos,hn]


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
