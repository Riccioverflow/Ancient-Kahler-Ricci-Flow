import FullKRF.PicDerivativeOp
import FullKRF.PicMixedJet
import FullKRF.ShrinkSlices

/-! # The first covariant derivative annihilates every real null plane -/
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
namespace Jacobi
variable [NeZero n] {a b : TangentSpace (𝓡 n) x}

theorem derivative_at_null (h : WeakPIC2 F) (ht : t < 0)
    (hz : paperRm (gₜ) x a b a b = 0) (y c : Tx) :
    derivativeOp (gₜ) y a b c = 0 := by
  have ha := flow_algebra h ht x a b hz
  apply joint (self_diag (gₜ) a) (self_mixed ha.row) ha.comm
  intro r s w hr hs
  rw [derivative_eval,map_zero,zero_apply]
  by_cases h₀ : r = 0
  · have hw : paperRm (gₜ) x a w a w = 0 := by
      rw [← block_eval,hr,h₀,zero_smul,map_zero,zero_apply]
    exact common_null h ht hz hw y c
  have he := zero_eigenplane ha.product hr hs
  have H := Eternal.algebraic (gₜ) x
  let p := r • b - s • a
  have hp : paperRm (gₜ) x p a p a = 0 := by
    have hu := H.anti_first a a p a
    change paperRm (gₜ) x (r • b - s • a) a p a = 0
    rw [sub_eq_add_neg,← neg_smul,H.add_left,H.smul_left,H.smul_left,
      H.anti_first b a,ha.row]
    rw [show paperRm (gₜ) x a a p a = 0 by linarith only [hu]]
    ring
  have hh := common_null h ht hp he y c
  have hd : dRm (gₜ) x y a a c w = 0 := by
    linarith only [dRm_skew (gₜ) x y a a c w]
  unfold p at hh
  rw [sub_eq_add_neg,← neg_smul,dRm_add,dRm_smul,dRm_smul,hd,dRm_skew (gₜ) x y b a,
    mul_zero,add_zero] at hh
  exact neg_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h₀)

theorem null_derivative (h : WeakPIC2 F) (ht : t < 0)
    (hz : paperRm (gₜ) x a b a b = 0) (y c d : Tx) :
    dRm (gₜ) x y a b c d = 0 := by
  rw [← derivative_eval,derivative_at_null h ht hz,map_zero,zero_apply]

theorem shrinker_null_derivative [ConnectedSpace M] {f : C^∞⟮Iₙ,M;ℝ⟯}
    (h : RicciShrinker G f) (hp : ∀ z, PIC2 (paperRm G z))
    (hz : paperRm G x a b a b = 0) (y c d : Tx) :
    dRm G x y a b c d = 0 := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace Iₙ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  rw [← h.ancient_slice] at hz ⊢
  exact null_derivative (h.ancient_pic hp) (by norm_num) hz y c d

attribute [local instance 100] LieRing.ofAssociativeRing

theorem derivative_mem (h : WeakPIC2 F) (ht : t < 0) (y p q : Tx) :
    derivativeOp (gₜ) y p q ∈ (flow_algebra h ht x).lie := by
  refine ⟨derivative_skew _ _ _ _,?_⟩
  intro a b hz
  rw [derivative_eval,dRm_pair,null_derivative h ht hz]

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
