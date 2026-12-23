import FullKRF.PicHolonomy
import KRFRank.SlotCommutator
import KRFRank.NullIsometry

/-! # A tensor equality preserved under transport is preserved under the curvature action -/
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

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open RicciIdentity.Tensor0S
variable {k : ℕ}
    {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) k}
    {r s' : Fin k → TangentSpace (𝓡 n) x}
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞)

/-- Tensor evaluations that coincide after every parallel transport. -/
def Agree (G : SmoothRiemannianMetric Iₙ M) (B : TF k) {x : M}
    (r s : Fin k → TangentSpace Iₙ x) :=
  ∀ (y : M) (A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y),
    Transport G (p := x) (q := y) A → B y (fun i => A (r i)) = B y (fun i => A (s i))

omit [SigmaCompactSpace M] [T2Space M] in
theorem Agree.move (h : Agree G B (x := x) r s') (ha : Transport G (p := x) (q := y) A) :
    Agree G B (x := y) (fun i => A (r i)) (fun i => A (s' i)) :=
  fun z L hl => h z (A.trans L) (ha.trans hl)

variable [NeZero n] [CompactSpace M]

theorem Agree.derivative (h : Agree G B (x := x) r s') (a : Tx) :
    metricNabla0S G B x (Fin.cons a r) = metricNabla0S G B x (Fin.cons a s') := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨γ,hγ,rfl,hw⟩ := curve_with_velocity G x a
  change mfderiv Iᵣ Iₙ γ 0 (1:ℝ) = a at hw
  subst a
  let h₂ : ContMDiff Iᵣ Iₙ (2 : ℕ∞) γ := hγ.of_le (by decide)
  let Y := parallelTransportSectionOnIcc G γ h₂ zero_lt_one
  have hy (v) (t) (ht : t ∈ Icc (0:ℝ) 1) : Stationary G γ (Y v) t :=
    ⟨parallelTransportSectionOnIcc_differentiableAt _ _ _ _ _ ht,
     parallelTransportSectionOnIcc_covDerivAlong _ _ _ _ _ ht⟩
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have he (v) : Y v 0 = v := parallelTransportSectionOnIcc_initial _ _ _ _ _
  let V (z : Fin k → TangentSpace Iₙ (γ 0)) (t : ℝ) := fun i => Y (z i) t
  have hd (z : Fin k → TangentSpace Iₙ (γ 0)) :
      HasDerivAt (fun t => B (γ t) (V z t))
        (metricNabla0S G B (γ 0) (Fin.cons (mfderiv Iᵣ Iₙ γ 0 (1:ℝ)) z)) 0 := by
    have hh := stationary_derivative B hγ (fun i => Y (z i)) (t := 0) (fun _ => hy _ _ h₀)
    simp only [he] at hh
    exact hh
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      B (γ t) (V r t) = B (γ t) (V s' t) := by
    rcases ht.1.eq_or_lt with rfl|ht'
    · simp only [V,he]
      exact h _ _ (Transport.refl _)
    let D := parallelTransportLinearEquivOnIcc G γ h₂ ht'
    have hm (z : Fin k → TangentSpace Iₙ (γ 0)) : V z t = fun i => D (z i) := by
      funext i
      exact (stationary_endpoint hγ ht' (Y (z i)) (fun q hq =>
        hy _ q (Icc_subset_Icc (le_refl (0:ℝ)) ht.2 hq))).trans (congrArg D (he _))
    rw [hm,hm]
    exact h _ _ (Transport.step hγ ht')
  exact (uniqueDiffOn_Icc zero_lt_one (0:ℝ) h₀).eq_deriv _
    (hd r).hasDerivWithinAt ((hd s').hasDerivWithinAt.congr hc (hc 0 h₀))

theorem Agree.prepend (h : Agree G B (x := x) r s') (a : Tx) :
    Agree G (metricNabla0S G B) (x := x) (Fin.cons a r) (Fin.cons a s') := by
  intro y L hl
  have he (z : Fin k → Tx) :
      (fun i => L ((Fin.cons a z : Fin (k+1) → Tx) i)) = Fin.cons (L a) (fun i => L (z i)) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [he,he]
  exact (h.move hl).derivative _
theorem Agree.commutator (h : Agree G B (x := x) r s') (a b : Tx) :
    ∑ i, B x (Function.update r i (riemannOp (metricCov G) x a b (r i))) =
    ∑ i, B x (Function.update s' i (riemannOp (metricCov G) x a b (s' i))) := by
  have hd (w v : Tx) :
      metricNabla0S G (metricNabla0S G B) x (metricTraceInput (I := Iₙ) w v r) =
      metricNabla0S G (metricNabla0S G B) x (metricTraceInput (I := Iₙ) w v s') := by
    have he (z : Fin k → Tx) : metricTraceInput (I := Iₙ) w v z = Fin.cons w (Fin.cons v z) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    rw [he,he]
    exact (h.prepend v).derivative w
  have hr := slot_ricci_identity G B x a b r
  have hs := slot_ricci_identity G B x a b s'
  rw [hd,hd,hs] at hr
  simpa only [curvatureAction0SAt,slot_rm13,oneFormAtSlot0S_apply,neg_inj] using hr.symm

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
