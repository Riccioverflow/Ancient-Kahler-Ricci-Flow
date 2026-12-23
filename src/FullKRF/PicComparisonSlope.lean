import FullKRF.PicComparisonCompare
import FullKRF.PicComparisonPath
import FullKRF.PicBarrierSlope

/-! # The zero derivative of a normal support test and propagation of all dual zeros -/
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

open Asymptotics
variable [CompactSpace M] [NeZero n]

theorem IsNormal.flat (hc : C.ContactProperty)
    (hB : IsNormal G B x) (p : Test) :
    (fun y => C.best B p y - C.best B p x) =o[𝓝 x]
      (fun y => extChartAt Iₙ x y - extChartAt Iₙ x x) := by
  rw [isLittleO_iff]
  intro ε hε
  let β := Classical.arbitrary (SmoothBumpFunction Iₙ x)
  let a := extChartAt Iₙ x
  let W := {z | z ∈ a.source ∧ (β =ᶠ[𝓝 z] 1) ∧ ∀ u, C.Matches z u →
      ∀ w : Eₙ, |diff G B z u (tangentConstInChart (I := Iₙ) x w z)| ≤ ε/2/2 * ‖w‖}
  have hW : W ∈ 𝓝 x := inter_mem (extChartAt_source_mem_nhds x)
    (inter_mem (eventually_eventually_nhds.mpr β.eventuallyEq_one)
      (hB.small C (half_pos (half_pos hε))))
  obtain ⟨d,hd,hcost⟩ := LocalPairs.cost_near β hW
  obtain ⟨R,hR,hR'⟩ := C.upper B p
  let D := (R+1)/d
  have hD : 0 < D := by unfold D; positivity
  have hDd : R ≤ D*d := by rw [show D*d = R+1 from div_mul_cancel₀ _ hd.ne']; linarith
  have ha : ContinuousAt a x := continuousAt_extChartAt x
  have hn : ContinuousAt (fun y => ‖a y - a x‖) x := (ha.sub continuousAt_const).norm
  have hk : ∀ᶠ y in 𝓝 x, D * ‖a y - a x‖ < ε/2 :=
    ((continuousAt_const.mul hn).eventually (Iio_mem_nhds (by simpa using half_pos hε)))
  filter_upwards [hW,ha.eventually hcost,hk] with y hy hy' hyc
  have ht : D * ‖a y - a x‖^2 + ε/2 * ‖a y - a x‖ ≤ ε * ‖a y - a x‖ := by
    linarith [mul_le_mul_of_nonneg_right hyc.le (norm_nonneg (a y - a x))]
  have h₁ := compare_near hc hD (half_pos hε) hDd hR' (β := β) (mem_extChartAt_source x)
    hy.2.1.self_of_nhds hcost.self_of_nhds
  have h₂ := compare_near hc hD (half_pos hε) hDd hR' (β := β) hy.1
    β.eq_one hy'
  dsimp only at h₁ h₂
  rw [norm_sub_rev] at h₂
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [h₂.trans ht],h₁.trans ht⟩

theorem IsNormal.curve (hc : C.ContactProperty)
    (hB : IsNormal G B (γ s)) (hγ : MDifferentiableAt Iᵣ Iₙ γ s) (p : Test) :
    HasDerivAt (fun r => C.best B p (γ r)) 0 s := by
  let a := extChartAt Iₙ (γ s)
  have hd : DifferentiableAt ℝ (a ∘ γ) s :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_extChartAt (mem_chart_source Eₙ (γ s))).comp s hγ)
  rw [hasDerivAt_iff_isLittleO]
  simp only [smul_zero,sub_zero]
  exact ((hB.flat hc p).comp_tendsto hγ.continuousAt).trans_isBigO hd.isBigO_sub

theorem ContactProperty.carries (hc : C.ContactProperty) : C.CarriesZeros := by
  apply carries_of_steps
  intro γ hγ b hb
  exact C.preserves_step hγ hb fun p s _ hn =>
    hn.curve hc (hγ.mdifferentiable (by simp) s) p


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
