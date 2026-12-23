import KRFRank.PairDiffContinuity
import KRFRank.RicciRange
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint

/-! # Continuity of the error in the parabolic derivative comparison -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace TwoPlanes
open Harnack.Local
open Harnack Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {x : M} {u v : TangentSpace I x}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

variable [SigmaCompactSpace M] {F : AncientFlow I M}


variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}
  {w l : ∀ q, TangentSpace I (b q)}


open TensorNabla.Regularity
open DifferentialGeometry.Analysis.Calculus
local notation "Fn" => C^∞⟮I,M;ℝ⟯

open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

def rateForm (g : SmoothRiemannianMetric I M) (B : TF 2) (x : M) : Form (TangentSpace I x) := by
  refine LinearMap.mk₂ ℝ (formRate g B x) ?_ ?_ ?_ ?_
  all_goals
    intro a y d
    simp only [formRate,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring

theorem formRate_cont (F : AncientFlow I M) (B : TF 2)
    (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q < 0)
    (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => formRate (F.S.metric (τ q)) B (b q) (w q) (l q)) z := by
  apply slot_two hw hl (fun q => rateForm (F.S.metric (τ q)) B (b q))
  intro U V
  let R (q : P) := ricciSharp (F.S.metric (τ q)) (b q)
  have hr (X : VF I M) : Continuous (fun q =>
      (⟨b q,R q (X (b q))⟩ : TangentBundle I M)) := by
    have hc := (ricciSharp_family_contMDiffOn F.S F.onPast).continuousOn.comp_continuous
      (hτ.prodMk hb) (fun q => ⟨ht q,mem_univ _⟩)
    exact hc.clm_bundle_apply (X.contMDiff.continuous.comp hb)
  have hc (a d : ∀ q, TangentSpace I (b q))
      (ha : Continuous (fun q => (⟨b q,a q⟩ : TangentBundle I M)))
      (hd : Continuous (fun q => (⟨b q,d q⟩ : TangentBundle I M))) :
      ContinuousAt (fun q => formAt B (b q) (a q) (d q)) z := by
    let Z : Fin 2 → (q : P) → TangentSpace I (b q) := ![a,d]
    have hv (i : Fin 2) : Continuous (fun q =>
        (⟨b q,Z i q⟩ : TangentBundle I M)) := by
      fin_cases i
      · exact ha
      · exact hd
    have h := continuous_section_apply_base (𝕜 := ℝ) (I := I) (M := M) (P := P)
      (n := 2) b hb (fun q => B (b q)) (B.contMDiff.continuous.comp hb) Z hv
    have he (q : P) : (fun i => Z i q) = vec2 (I := I) (a q) (d q) := by
      funext i; fin_cases i <;> rfl
    simp only [he] at h
    exact h.continuousAt
  exact (hc _ _ (hr U) (V.contMDiff.continuous.comp hb)).add
    (hc _ _ (U.contMDiff.continuous.comp hb) (hr V))

theorem pairCost_cont (F : AncientFlow I M) (B : TF 2) (f : Fn) (C : ℝ)
    (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q < 0)
    (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => pairCost (F.S.metric (τ q)) B f C (b q) (w q) (l q)) z := by
  have ht' (q) := (ht q).le
  have hR := (continuousAt_const (y := (2:ℝ))).mul (ric_cont F hτ hb ht' hw hw)
  have hS := (continuousAt_const (y := (2:ℝ))).mul (ric_cont F hτ hb ht' hl hl)
  have hd := F.onPast.smoothMetric.leviCivitaLaplacian_continuousOn
    (J := Iio 0) (Subset.rfl) isOpen_Iio.uniqueDiffOn f.contMDiff
  have h := hd.comp_continuous (hτ.prodMk hb) (fun q => ⟨ht q,mem_univ _⟩)
  exact (((continuousAt_const.mul (hR.add hS)).add continuousAt_const).add
    (formRate_cont F B hτ hb ht hw hl)).sub ((rough_cont F B hτ hb ht hw hl).sub h.continuousAt)

end TwoPlanes
end AncientKRF
end
