import FullKRF.PicDeform
import FullKRF.PicPenaltyGram

/-! # A lower bound on the curvature reaction from a vertical Hessian test -/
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

open Matrix
omit [SigmaCompactSpace M]

def VerticalBound (G : SmoothRiemannianMetric Iₙ M) (u v : Cx) (δ : ℝ) :=
  ∀ a b : Cx, 2 * sec G u v - 2 * δ * (mag G a + mag G b) ≤
    sec G (u+a) (v+b) + sec G (u-a) (v-b)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
theorem lift_sub (e : Fin d → Tx) (z w : Vec (Fin d)) :
    lift e (z-w) = lift e z - lift e w := by
  apply eq_sub_iff_add_eq.mpr
  rw [← lift_add,sub_add_cancel]

theorem gram_trace {E : Module.Basis (Fin rnk) ℝ Tx}
    (he : ∀ i j, G.inner x (E i) (E j) = if i = j then 1 else 0) (z w : Vec (Fin rnk)) :
    ((coordinates G E).gram z w).trace.re = rho G (lift E z) + rho G (lift E w) := by
  have hv (p : Vec (Fin rnk)) :
      (ric (coordinates G E) (star p) p).re = rho G (lift E p) := by
    have hn (a y u v : Tx) : paperRm G x (-a) y u v = -paperRm G x a y u v :=
      neg₁ (Eternal.algebraic _ _) _ _ _ _
    simp only [rho,ric,coordinates,frame_cross,Complex.re_sum,lift_star,starVec,interlace,
      extendPair,Complex.add_re,Complex.sub_re,Complex.I_mul_re,Complex.add_im,Complex.ofReal_im,
      Complex.ofReal_re,hn,neg_zero,Finset.sum_const_zero,add_zero,sub_neg_eq_add,
      Finset.sum_add_distrib,real_trace he]
  rw [← hv,← hv]
  simp only [Matrix.trace,Fintype.sum_sum_type,diag_apply,Form.gram,fromBlocks_apply₁₁,
    fromBlocks_apply₂₂,of_apply,Complex.add_re,ric]

theorem VerticalBound.reaction (h : VerticalBound G u v δ) :
    -2 * δ * (rho G u + rho G v + n * δ) ≤
      2 * value (curvatureQuadraticCombination G (metricRm04 G) x) u v := by
  obtain ⟨E,he⟩ := exists_orthonormal_basis G x
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  have hl : (coordinates G E).LowerTest z w δ := by
    intro p q
    simpa only [← lift_add,← lift_sub,sec_lift,mag_lift he] using h (lift E p) (lift E q)
  have hh := hl.reaction_bound
  rw [gram_trace he,value_reaction he,Fintype.card_fin,
    congrArg (Nat.cast : ℕ → ℝ) (show Module.finrank ℝ Tx = n from finrank_euclideanSpace_fin)] at hh
  exact hh


end Deform

end Isotropic

end Paper
end AncientKRF
end
