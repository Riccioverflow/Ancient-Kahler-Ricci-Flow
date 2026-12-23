import FullKRF.PicRowSlots

/-! # Curvature action on the span of all covariant derivative rows -/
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
    {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) (k+2)}
    {r : Fin k → TangentSpace (𝓡 n) x}
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞)

namespace Rows


omit [SigmaCompactSpace M]

def act {V : Type*} (D : V → V) (f : V → V → ℝ) (p q : V) := f (D p) q + f p (D q)

theorem Jet.acted (h : Jet G B) (r : Fin k → Tx) (a b : Tx) :
    act (operator G x a b) (row B (x := x) r) ∈ space G x := by
  let D := operator G x a b
  let C := metricNabla0S G (metricNabla0S G B)
  have hD : act D (row B (x := x) r) =
      row C (x := x) (Fin.cons b (Fin.cons a r)) -
      row C (x := x) (Fin.cons a (Fin.cons b r)) -
      ∑ i, row B (x := x) (Function.update r i (D (r i))) := by
    funext z w
    have hh := slot_ricci_identity G B x a b (slots r z w)
    simp only [curvatureAction0SAt,slot_rm13,oneFormAtSlot0S_apply] at hh
    have he (p q : Tx) (t : Fin (k+2) → Tx) :
        metricTraceInput (I := Iₙ) p q t = Fin.cons p (Fin.cons q t) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    rw [he,he,slots_act] at hh
    simp only [act,Pi.sub_apply,Finset.sum_apply,row,slots_cons]
    change C x _ - C x _ = -((∑ i, B x (slots (Function.update r i (D (r i))) z w)) +
      B x (slots r (D z) w) + B x (slots r z (D w))) at hh
    linarith only [hh]
  rw [hD]
  exact (space G x).sub_mem ((space G x).sub_mem (h.step.step.mem _) (h.step.step.mem _))
    (Submodule.sum_mem _ (fun _ _ => h.mem _))

theorem act_mem {f : Tx → Tx → ℝ} (hf : f ∈ space G x) (a b : Tx) :
    act (operator G x a b) f ∈ space G x := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,B,h,r,rfl⟩ := hf
    exact h.acted r a b
  | zero =>
    simpa only [show act (operator G x a b) 0 = 0 by funext z w; simp [act]]
      using (space G x).zero_mem
  | add f g _ _ ih jh =>
    have he : act (operator G x a b) (f+g) = act (operator G x a b) f +
        act (operator G x a b) g := by
      funext z w
      simp only [act,Pi.add_apply]
      ring
    rw [he]
    exact (space G x).add_mem ih jh
  | smul c f _ ih =>
    have he : act (operator G x a b) (c • f) = c • act (operator G x a b) f := by
      funext z w
      simp only [act,Pi.smul_apply,smul_add]
    rw [he]
    exact (space G x).smul_mem c ih

end Rows

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
