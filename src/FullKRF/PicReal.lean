import FullKRF.PicGeometry

/-! # Real components of the curvature evaluated on a complex plane -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner
omit [SigmaCompactSpace M] [T2Space M]

def combine {V : Type*} (A : V → V → V → V → ℝ) (u v : V × V) : ℝ :=
  (A u.1 v.1 u.1 v.1 - A u.2 v.2 u.1 v.1) -
  (A u.1 v.1 u.2 v.2 - A u.2 v.2 u.2 v.2) +
  ((A u.1 v.2 u.1 v.2 + A u.2 v.1 u.1 v.2) +
   (A u.1 v.2 u.2 v.1 + A u.2 v.1 u.2 v.1))

theorem value_real (A : Tensor0SSpace 4 (𝓡 n) x) (u v : Cx) :
    value A u v = combine (fun a b c d => A (vec4 a b c d)) u v := by
  let T := (tensor0SSpaceFiberContinuousLinearEquiv (I := 𝓡 n) 4 x A).toMultilinearMap
  have h₁ (a b c d : Tx) : A (vec4 (-a) b c d) = -A (vec4 a b c d) := by
    have hh := T.map_update_neg (vec4 (I := 𝓡 n) a b c d) 0 a
    convert hh using 2 <;> change T _ = T _ <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
  have h₂ (a b c d : Tx) : A (vec4 a (-b) c d) = -A (vec4 a b c d) := by
    have hh := T.map_update_neg (vec4 (I := 𝓡 n) a b c d) 1 b
    convert hh using 2 <;> change T _ = T _ <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
  simp [value,combine,extendCurvature,extendPair,starVec,h₁,h₂]
  ring

end Isotropic

end Paper
end AncientKRF
end
