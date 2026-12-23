import FullKRF.PicBarrierAlong
import FullKRF.DualContact
import FullKRF.PicComparisonFrame

/-! # Finite sums of horizontal jets and the exponential test -/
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

open Harnack.Jets DualSlice
variable {ι : Type*} [Fintype ι]

theorem sum_second {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i, AtSecond (f i) (a i)) :
    AtSecond (fun s => ∑ i, f i s) (∑ i, a i) := by
  choose d hd hd' using hf
  refine ⟨fun s => ∑ i, d i s,?_,?_⟩
  · filter_upwards [eventually_all.mpr hd] with s hs
    exact HasDerivAt.fun_sum fun i _ => hs i
  exact HasDerivAt.fun_sum fun i _ => hd' i

theorem scale_second {f : ℝ → ℝ} {a : ℝ} (hf : AtSecond f a) (c : ℝ) :
    AtSecond (fun s => c * f s) (c*a) := by
  obtain ⟨d,hd,hd'⟩ := hf
  exact ⟨fun s => c * d s,hd.mono (fun _ hs => hs.const_mul c),hd'.const_mul c⟩

theorem minimum_bump {f a : ℝ → ℝ} {p q d k H : ℝ}
    (hf : AtSecond f p) (ha : AtSecond a q) (hd : HasDerivAt a d 0) (hk : 1 ≤ k)
    (hm : IsLocalMin (fun s => f s - DualSlice.bump k H (a s)) 0) :
    DualSlice.speed k H (a 0) * (k*d^2 + q) ≤ p := by
  have h : IsLocalMin (fun s => f s - k⁻¹ * boost k H (a s)) 0 := by
    simpa only [DualSlice.bump,DualSlice.speed,div_eq_inv_mul,boost] using hm
  have hh := hf.compare_boost ha hd h
  rw [TwoPlanes.slope,← mul_assoc,inv_mul_cancel₀ (zero_lt_one.trans_le hk).ne',one_mul,
    add_comm q] at hh
  exact hh

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
