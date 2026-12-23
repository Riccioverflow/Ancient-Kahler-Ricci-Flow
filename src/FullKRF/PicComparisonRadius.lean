import FullKRF.PicComparisonCritical
import FullKRF.PicComparisonConeMax
import FullKRF.PicComparisonSmall

/-! # A zero maximizing the cone test must be at its center -/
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

omit [SigmaCompactSpace M] [CompactSpace M] [NeZero n] in
theorem cone_zero (hc : C.ContactProperty)
    (hC : 0 ≤ c₀) (hε : 0 < ε)
    {β : SmoothBumpFunction Iₙ x} {r : Eₙ} {y : M}
    {v : Idx → TangentSpace Iₙ y} (hq : C.ZeroAt y v q)
    (hm : ∀ w : M, ∀ u l, C.ZeroAt w u l →
      weight B p w u l - c₀ * TwoPlanes.chartCost β r w - ε * Real.sqrt (TwoPlanes.chartCost β r w) ≤
      weight B p y v q - c₀ * TwoPlanes.chartCost β r y - ε * Real.sqrt (TwoPlanes.chartCost β r y))
    (hl : ∀ w, TwoPlanes.chartCost β r w ≤ TwoPlanes.chartCost β r y →
      w ∈ (extChartAt Iₙ x).source ∧ (β =ᶠ[𝓝 w] 1) ∧
      ∀ u, C.Matches w u → ∀ a : Eₙ,
        |diff G B w u (tangentConstInChart (I := Iₙ) x a w)| ≤ ε/2 * ‖a‖) :
    TwoPlanes.chartCost β r y = 0 := by
  by_contra hn
  let z := TwoPlanes.chartCost β r y
  have hz : 0 < z := lt_of_le_of_ne (TwoPlanes.chartCost_nonneg β r y) (Ne.symm hn)
  let D := ε/(2*Real.sqrt z) + c₀
  have hD : (D-c₀)*(2*Real.sqrt z) = ε := by
    unfold D
    rw [add_sub_cancel_right,div_mul_cancel₀ _ (by positivity)]
  let f : Fn := ⟨fun y => D*TwoPlanes.chartCost β r y,contMDiff_const.mul (chartCost_smooth β r)⟩
  obtain ⟨m,U,l,hp,hh,hd⟩ := hc B f p hq
  have he : TwoPlanes.chartCost β r m = z :=
    HorizontalSet.cone_contact_radius hz (TwoPlanes.chartCost_nonneg β r m) hD hε (hm m U l hp) hh
  obtain ⟨hs,hb,hsmall⟩ := hl m he.le
  let w := extChartAt Iₙ x m - r
  have hw : ‖w‖^2 = z := (chartCost_eq β hb.self_of_nhds).symm.trans he
  have hf : HasDerivAt (fun t : ℝ => D*t) D (‖w‖^2) := by
    simpa only [mul_one] using (hasDerivAt_id' (‖w‖^2)).const_mul D
  have hd' := chartCost_radial (r := r) hs hb hf f.contMDiff
  have hv : diff G B m U (tangentConstInChart (I := Iₙ) x w m) = D * (2*‖w‖^2) :=
    (hd _).trans hd'
  have hl' : D * (2*‖w‖^2) ≤ ε/2 * ‖w‖ := by
    rw [← hv]
    exact (le_abs_self _).trans (hsmall U hp.1 w)
  have hsq : Real.sqrt z = ‖w‖ := by rw [← hw,Real.sqrt_sq (norm_nonneg _)]
  rw [hsq] at hD
  have hn' : 0 < ‖w‖ := hsq ▸ Real.sqrt_pos.mpr hz
  have hd'' := congrArg (fun a => a * ‖w‖) hD
  linarith [mul_pos hε hn',mul_nonneg hC (sq_nonneg ‖w‖)]


end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
