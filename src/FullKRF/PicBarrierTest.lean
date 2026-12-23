import FullKRF.PicDeform
import KRFRank.PairCostContinuity

/-! # Unconstrained quadratic tests for pairs of complex tangent vectors -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}

def readOne (A : TF₁) (x : M) : TangentSpace Iₙ x →ₗ[ℝ] ℝ := by
  have he (a b : TangentSpace Iₙ x) :
      Function.update (fun _ : Fin 1 => a) 0 b = fun _ => b := by
    funext i; fin_cases i; rfl
  refine { toFun := fun z => A x (fun _ => z), map_add' := ?_, map_smul' := ?_ }
  · intro a b
    simpa only [he] using (A x).map_update_add (fun _ => a) 0 a b
  intro c a
  simpa only [he,smul_eq_mul,RingHom.id_apply] using (A x).map_update_smul (fun _ => a) 0 c a

def linear (B : Quad) (u v : Cx) : ℝ :=
  readOne (B 0) x u.1 + readOne (B 1) x u.2 + readOne (B 2) x v.1 + readOne (B 3) x v.2

def test (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (f : Fn) (u v : Cx) :=
  linear B u v - (mag G u + mag G v) - f x

def vertical (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (u v : Cx) :=
  readOne (B 0) x (ricciSharp G x u.1) + readOne (B 1) x (ricciSharp G x u.2) +
    readOne (B 2) x (ricciSharp G x v.1) + readOne (B 3) x (ricciSharp G x v.2)

def horizontal (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (f : Fn) (u v : Cx) (w : Tx) :=
  metricNabla0S G (B 0) x (vec2 w u.1) + metricNabla0S G (B 1) x (vec2 w u.2) +
    metricNabla0S G (B 2) x (vec2 w v.1) + metricNabla0S G (B 3) x (vec2 w v.2) -
    mvfderiv (I := Iₙ) (f : M → ℝ) x w

def trace (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (f : Fn) (u v : Cx) :=
  readOne (roughLap0SField G (B 0)) x u.1 + readOne (roughLap0SField G (B 1)) x u.2 +
    readOne (roughLap0SField G (B 2)) x v.1 + readOne (roughLap0SField G (B 3)) x v.2 -
    laplacian (leviCivitaConnection G) G (f : M → ℝ) x

def cost (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (f : Fn) (u v : Cx) :=
  2 * (rho G u + rho G v + n) + vertical G B u v - trace G B f u v

omit [SigmaCompactSpace M] [T2Space M] in
theorem test_second (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (f : Fn) (u v p q : Cx) :
    test G B f (u+p) (v+q) + test G B f (u-p) (v-q) =
      2 * test G B f u v - 2 * (mag G p + mag G q) := by
  simp only [test,linear,mag,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    map_add,map_sub,add_apply,sub_apply]
  ring

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
