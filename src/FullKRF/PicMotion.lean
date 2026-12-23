import FullKRF.PicGeometry
import KRFRank.Gauge
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Tensor
import DifferentialGeometry.Analysis.Calculus.Multilinear

/-! # Evolution of the curvature tensor in an isometric time gauge -/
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

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner
variable (P : PastGauge F.S)
local notation "gₜ" => F.S.metric t

def move (t s : ℝ) (a : Tx) : Tx :=
  P.U s x ((P.U t x).symm a)

def travel (t s : ℝ) (u : Cx) : Cx := (move P t s u.1, move P t s u.2)

@[simp] theorem move_self (a : Tx) : move P t t a = a :=
  (P.U t x).apply_symm_apply a

@[simp] theorem travel_self (u : Cx) : travel P t t u = u := by simp [travel]

theorem move_inner (ht : t ≤ 0) (hs : s ≤ 0) (a b : Tx) :
    (F.S.metric s).inner x (move P t s a) (move P t s b) = (gₜ).inner x a b := by
  rw [move,move,P.iso s hs,← P.iso t ht]
  simp

theorem travel_bil (ht : t ≤ 0) (hs : s ≤ 0) (u v : Cx) :
    bil (F.S.metric s) (travel P t s u) (travel P t s v) = bil (gₜ) u v := by
  simp only [bil,travel,move_inner P ht hs]

theorem travel_mag (ht : t ≤ 0) (hs : s ≤ 0) (u : Cx) :
    mag (F.S.metric s) (travel P t s u) = mag (gₜ) u := by
  simp only [mag,travel,move_inner P ht hs]

theorem move_deriv (ht : t < 0) (a : Tx) :
    HasDerivAt (fun s => move P t s a) (ricciSharp (gₜ) x a) t := by
  simpa only [move,ContinuousLinearEquiv.apply_symm_apply] using P.ode t ht x ((P.U t x).symm a)

theorem tensor_move (ht : t < 0) (a b c d : Tx) :
    HasDerivAt (fun s => metricRm04 (F.S.metric s) x
      (vec4 (move P t s a) (move P t s b) (move P t s c) (move P t s d)))
      (roughLap0SField (gₜ) (metricRm04 (gₜ)) x (vec4 a b c d) -
        2 * curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x (vec4 a b c d)) t := by
  let p := vec4 (I := 𝓡 n) a b c d
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := 𝓡 n) 4 x
  have hh := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (riemann_tensor_hasDerivAt_of_solution F.S F.onPast ⟨t,ht⟩ x)
  have hv := hh.continuousMultilinearMap_apply (g := fun i s => move P t s (p i))
    (g' := fun i => ricciSharp (gₜ) x (p i)) (fun i => move_deriv P ht _)
  have eq (s : ℝ) : vec4 (I := 𝓡 n) (move P t s a) (move P t s b)
      (move P t s c) (move P t s d) = fun i => move P t s (p i) := by
    funext i; fin_cases i <;> rfl
  simp only [eq]
  refine hv.congr_deriv ?_
  simp only [move_self]
  change (roughLap0SField (gₜ) (metricRm04 (gₜ)) x -
    (2 : ℝ) • curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x -
    ricciDrift (gₜ) x) p + (∑ i, metricRm04 (gₜ) x
      (Function.update p i (ricciSharp (gₜ) x (p i)))) = _
  rw [Tensor0SSpace.sub_apply,Tensor0SSpace.sub_apply,Tensor0SSpace.smul_apply,smul_eq_mul]
  refine (add_right_inj _).mpr ?_ |>.trans (sub_add_cancel _ (ricciDrift (gₜ) x p))
  rw [Fin.sum_univ_four,show p = vec4 (I := 𝓡 n) a b c d from rfl,ricciDrift_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  all_goals
    congr 1
    funext i
    fin_cases i <;> rfl

end Isotropic

end Paper
end AncientKRF
end
