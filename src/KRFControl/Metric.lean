import KRFControl.Pairs
import KRFReduction.Lift
import KRFHarnack.ScalarContact
import KRFSplitting.Eigen
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.ShiControl

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

def ip (g : SmoothRiemannianMetric I M) (x : M) : Form (TangentSpace I x) where
  toFun u := (g.inner x u).toLinearMap
  map_add' a b := by ext; simp
  map_smul' r v := by ext; simp

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem ip_eval (g : SmoothRiemannianMetric I M) (x : M) (w v : TangentSpace I x) :
    ip g x w v = g.inner x w v := rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem euclidean (h : IsKahler g J) (x : M) : Euclidean (ip g x) (J x) := by
  refine ⟨g.symm x, ?_, h.orthogonal x⟩
  intro w
  by_cases hw : w = 0
  · simp [hw]
  · exact (g.pos x w hw).le

/-- A total family of clocks. Only values at t > a enter the Harnack estimates. -/
def clock (a t : ℝ) : HarnackClock where
  origin := if a < t then a else t-1
  time := t
  origin_lt_time := by split <;> linarith

theorem clock_origin {a t : ℝ} (h : a < t) : (clock a t).origin = a := by simp [clock,h]
theorem clock_elapsed {a t : ℝ} (h : a < t) : (clock a t).elapsed = t-a := by
  rw [HarnackClock.elapsed,clock_origin h]
  rfl

variable [SigmaCompactSpace M]

def system (h : EternalKappaSolution S J κ) (a : ℝ) :
    TestSystem (TangentSpace I : M → Type _) where
  g t x := ip (S.metric t) x
  J := J
  D t x := blocks S (clock a t) (h.kahler t) x
  euclidean t x := euclidean (h.kahler t) x
  positive t x := (S.metric t).pos x

theorem system_compatible (h : EternalKappaSolution S J κ) (a t : ℝ) (x : M) :
    Compatible ((system h a).D t x) (J x) :=
  blocks_compatible S (clock a t) (h.kahler t) x

theorem system_nonneg (h : EternalKappaSolution S J κ) (a t : ℝ) (x : M)
    (w v : TangentSpace I x) :
    let D := (system h a).D t x
    0 ≤ D.K w v w v + D.K (J x w) v (J x w) v := by
  let D := (system h a).D t x
  have k : D.K (J x w) v (J x w) v = D.K w (J x v) w (J x v) :=
    congrArg (fun B : Form (TangentSpace I x) => B v v) (D.rotated_B (system_compatible h a t x) w)
  change 0 ≤ D.K w v w v + D.K (J x w) v (J x w) v
  rw [k]
  change 0 ≤ kForm (S.metric t) x w v w v + kForm (S.metric t) x w (J x v) w (J x v)
  have hk := (h.kahler t).identities x
  rw [kForm_eval,kForm_eval,← hk.b_sectional]
  exact ((complexBK_iff hk).mp (h.bk t x)) w v

end Harnack
end AncientKRF
