import FullKRF.PicReal
import FullKRF.PicRange

/-! # Continuity of the complex curvature and bilinear test on moving fibers -/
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

open Harnack.Local Harnack
local notation "Iₙ" => (𝓡 n)
variable {P : Type*} [TopologicalSpace P] {p : P} {τ : P → ℝ} {m : P → M}
  {A B C D : ∀ z, TangentSpace (𝓡 n) (m z)}

theorem four_cont (F : AncientFlow Iₙ M) (hτ : Continuous τ) (hm : Continuous m)
    (ht : ∀ q, τ q ≤ 0) (ha : Slot Iₙ p m A) (hb : Slot Iₙ p m B)
    (hc : Slot Iₙ p m C) (hd : Slot Iₙ p m D) :
    ContinuousAt (fun q => metricRm04 (F.S.metric (τ q)) (m q)
      (vec4 (A q) (B q) (C q) (D q))) p := by
  have hh : ContinuousAt (fun q => kForm (F.S.metric (τ q)) (m q)
      (A q) (B q) (C q) (D q)) p := by
    apply slot_four ha hb hc hd (fun q => kForm (F.S.metric (τ q)) (m q))
    intro U V W X
    have h := tensor_cont F.onPast.rm04Cont hτ hm ht (z := p) ![U,V,W,X]
    have he (y : M) : (fun i => ![U,V,W,X] i y) = vec4 (I := Iₙ) (U y) (V y) (W y) (X y) := by
      funext i; fin_cases i <;> rfl
    simp only [he] at h
    simp only [kForm_eval]
    exact h.neg
  have h : ContinuousAt (fun q => -kForm (F.S.metric (τ q)) (m q)
      (A q) (B q) (C q) (D q)) p := hh.neg
  simpa only [kForm_eval,paperRm,neg_neg,metricRm04StandardAt_apply,metricRm04_apply] using h

theorem sec_cont (F : AncientFlow Iₙ M) (hτ : Continuous τ) (hm : Continuous m)
    (ht : ∀ q, τ q ≤ 0) (ha : Slot Iₙ p m A) (hb : Slot Iₙ p m B)
    (hc : Slot Iₙ p m C) (hd : Slot Iₙ p m D) :
    ContinuousAt (fun q => sec (F.S.metric (τ q)) (A q,B q) (C q,D q)) p := by
  suffices ContinuousAt (fun q => value (metricRm04 (F.S.metric (τ q)) (m q))
      (A q,B q) (C q,D q)) p by
    have h : ContinuousAt (fun q => -value (metricRm04 (F.S.metric (τ q)) (m q))
        (A q,B q) (C q,D q)) p := this.neg
    simpa only [value_rm,neg_neg] using h
  simp only [value_real,combine]
  have h₁ := four_cont F hτ hm ht ha hc ha hc
  have h₂ := four_cont F hτ hm ht hb hd ha hc
  have h₃ := four_cont F hτ hm ht ha hc hb hd
  have h₄ := four_cont F hτ hm ht hb hd hb hd
  have h₅ := four_cont F hτ hm ht ha hd ha hd
  have h₆ := four_cont F hτ hm ht hb hc ha hd
  have h₇ := four_cont F hτ hm ht ha hd hb hc
  have h₈ := four_cont F hτ hm ht hb hc hb hc
  exact ((h₁.sub h₂).sub (h₃.sub h₄)).add ((h₅.add h₆).add (h₇.add h₈))

theorem bil_cont (F : AncientFlow Iₙ M) (hτ : Continuous τ) (hm : Continuous m)
    (ht : ∀ q, τ q ≤ 0) (ha : Slot Iₙ p m A) (hb : Slot Iₙ p m B)
    (hc : Slot Iₙ p m C) (hd : Slot Iₙ p m D) :
    ContinuousAt (fun q => bil (F.S.metric (τ q)) (A q,B q) (C q,D q)) p := by
  have h₁ := (ip_cont F hτ hm ht ha hc).sub (ip_cont F hτ hm ht hb hd)
  have h₂ := (ip_cont F hτ hm ht ha hd).add (ip_cont F hτ hm ht hb hc)
  have he (z : ℂ) : z = ↑z.re + ↑z.im * Complex.I := (Complex.re_add_im z).symm
  let z := fun q => bil (F.S.metric (τ q)) (A q,B q) (C q,D q)
  change ContinuousAt z p
  rw [show z = fun q => ↑(z q).re + ↑(z q).im * Complex.I from funext (fun q => he (z q))]
  exact (Complex.continuous_ofReal.continuousAt.comp h₁).add
    ((Complex.continuous_ofReal.continuousAt.comp h₂).mul continuousAt_const)

end Isotropic

end Paper
end AncientKRF
end
