import KRFRank.PairTouchEstimate
import KRFRank.RoughFamily
import KRFRank.PairContinuous
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSectionsLocal

/-! # Simultaneous variation of time, point and the two test vectors -/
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

def frontForm (B : TF 3) (x : M) (z : TangentSpace I x) : Form (TangentSpace I x) := by
  have h₀ (a b c : TangentSpace I x) :
      Function.update (vec3 (I := I) z a b) 1 c = vec3 (I := I) z c b := by
    funext i; fin_cases i <;> rfl
  have h₁ (a b c : TangentSpace I x) :
      Function.update (vec3 (I := I) z a b) 2 c = vec3 (I := I) z a c := by
    funext i; fin_cases i <;> rfl
  refine LinearMap.mk₂ ℝ (fun v w => B x (vec3 z v w)) ?_ ?_ ?_ ?_
  · intro a b c
    simpa only [h₀] using (B x).map_update_add (vec3 z a c) 1 a b
  · intro a b c
    simpa only [h₀,smul_eq_mul] using (B x).map_update_smul (vec3 z b c) 1 a b
  · intro a b c
    simpa only [h₁] using (B x).map_update_add (vec3 z a b) 2 b c
  intro a b c
  simpa only [h₁,smul_eq_mul] using (B x).map_update_smul (vec3 z b c) 2 a c


omit [BoundarylessManifold I M] in
theorem pairDiff_cont (F : AncientFlow I M) (B : TF 2) (f : Fn) (X : SmoothField I M)
    (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q < 0)
    (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => pairDiff (F.S.metric (τ q)) B f (b q) (w q) (l q) (X (b q))) z := by
  have hd : ContinuousAt (fun q => mvfderiv (I := I) (f : M → ℝ) (b q) (X (b q))) z :=
    (Realization.contMDiffAt_mvfderiv_apply isOpen_univ (mem_univ (b z))
      f.contMDiff.contMDiffOn X.contMDiff.contMDiffOn).continuousAt.comp hb.continuousAt
  refine ContinuousAt.sub ?_ hd
  apply slot_two hw hl (fun q => frontForm (metricNabla0S (F.S.metric (τ q)) B) (b q) (X (b q)))
  intro U V
  have hc := ((derivative_family F.onPast.smoothMetric B 1).eval_continuous
    (P := P) (τ := τ) (b := b) (v := fun i q => ![X,U,V] i (b q))
    hτ ht hb (fun i => (![X,U,V] i).contMDiff.continuous.comp hb)).continuousAt (x := z)
  have he (x : M) : (fun i => ![X,U,V] i x) = vec3 (I := I) (X x) (U x) (V x) := by
    funext i; fin_cases i <;> rfl
  simp only [he] at hc
  exact hc

omit [BoundarylessManifold I M] in
theorem rough_cont (F : AncientFlow I M) (B : TF 2)
    (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q < 0)
    (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => roughLap0SField (F.S.metric (τ q)) B (b q) (vec2 (w q) (l q))) z := by
  apply slot_two hw hl (fun q => formAt (roughLap0SField (F.S.metric (τ q)) B) (b q))
  intro U V
  have hc := ((rough_family F.onPast.smoothMetric B).eval_continuous
    (P := P) (τ := τ) (b := b) (v := fun i q => ![U,V] i (b q))
    hτ ht hb (fun i => (![U,V] i).contMDiff.continuous.comp hb)).continuousAt (x := z)
  have he (x : M) : (fun i => ![U,V] i x) = vec2 (I := I) (U x) (V x) := by
    funext i; fin_cases i <;> rfl
  simp only [he] at hc
  exact hc

end TwoPlanes
end AncientKRF
end
