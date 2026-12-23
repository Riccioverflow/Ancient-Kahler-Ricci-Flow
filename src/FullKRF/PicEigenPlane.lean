import FullKRF.PicJacobi
import FullKRF.PicJoint

/-! # Each joint eigendirection yields a second vanishing real sectional curvature -/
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

open CurvatureTrace
omit [SigmaCompactSpace M]
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
local notation "Rₓ" => CurvatureTrace.operator G x
variable {A B : Module.End ℝ (TangentSpace (𝓡 n) x)}
namespace Jacobi

variable {a b : TangentSpace (𝓡 n) x}

theorem self_diag (G : SmoothRiemannianMetric Iₙ M) (a : Tx) : Self G (block G a a) := by
  intro z w
  rw [G.symm x z,block_eval,block_eval,(Eternal.algebraic G x).pair_swap]

theorem self_mixed (hz : ∀ z w, paperRm G x a b z w = 0) : Self G (block G a b) := by
  intro z w
  rw [G.symm x z,block_eval,block_eval]
  have ha := Eternal.algebraic G x
  have hh := ha.bianchi a b z w
  rw [hz,ha.anti_first z a,ha.pair_swap b z] at hh
  linarith only [hh]

theorem zero_eigenplane (h : block G a a * block G b b = block G a b * block G a b)
    {r s : ℝ} {w : Tx} (ha : block G a a w = r • w) (hb : block G a b w = s • w) :
    paperRm G x (r • b - s • a) w (r • b - s • a) w = 0 := by
  have hh : block G a a (block G b b w) = block G a b (block G a b w) :=
    DFunLike.congr_fun h w
  have hi := congrArg (fun t => G.inner x t w) hh
  rw [self_diag G a,ha] at hi
  simp only [hb,map_smul,smul_apply,smul_eq_mul,block_eval] at hi
  have hu := congrArg (fun t => G.inner x t w) ha
  have hv := congrArg (fun t => G.inner x t w) hb
  rw [block_eval,map_smul,smul_apply,smul_eq_mul] at hu hv
  have ht := Eternal.algebraic G x
  have he (u v p : Tx) : paperRm G x (r • u - s • v) w p w =
      r * paperRm G x u w p w - s * paperRm G x v w p w := by
    rw [sub_eq_add_neg,← neg_smul,ht.add_left,ht.smul_left,ht.smul_left]
    ring
  rw [he,ht.pair_swap b w,ht.pair_swap a w,he,he,ht.pair_swap b w a w]
  linear_combination r * hi + s^2 * hu - 2*r*s * hv

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
