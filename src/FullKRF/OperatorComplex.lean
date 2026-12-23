import FullKRF.RealRicci
import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorCone

/-! # Positive semidefinite curvature operator implies nonnegative complex sectional curvature -/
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

section Algebra
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ}

theorem PIC2.of_two_pairs (h : IsAlgCurvForm T)
    (h₂ : ∀ a b c d : V, ∀ r : ℝ,
      0 ≤ T a b a b + r * T a b c d + r * T c d a b + r*r * T c d c d) :
    PIC2 T := by
  have hn (a b c d : V) : T (-a) b c d = -T a b c d := by
    simpa using h.smul_left (-1) a b c d
  have hn₃ (a b c d : V) : T a b (-c) d = -T a b c d := by
    rw [h.pair_swap,hn,h.pair_swap c]
  have hn₄ (a b c d : V) : T a b c (-d) = -T a b c d := by
    rw [h.anti_last,hn₃,h.anti_last a b d,neg_neg]
  rintro ⟨a,b⟩ ⟨c,d⟩
  let r := T a c a c - T a c b d - T b d a c + T b d b d
  let s := T a d a d + T a d b c + T b c a d + T b c b c
  have hr : 0 ≤ r := by unfold r; linarith only [h₂ a c b d (-1)]
  have hs : 0 ≤ s := by unfold s; linarith only [h₂ a d b c 1]
  refine ⟨r+s,add_nonneg hr hs,?_⟩
  simp only [extendCurvature,extendPair,starVec,hn₃,hn₄,r,s]
  apply Complex.ext
  · simp; ring
  · simp
    linarith only [h.pair_swap a c a d,h.pair_swap a c b c,
      h.pair_swap b d a d,h.pair_swap b d b c]

end Algebra

omit [SigmaCompactSpace M] in
theorem PIC2.of_operator (x : M)
    (hop : metricAlgebraicCurvatureTensorAt G x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 n)) : PIC2 (paperRm G x) := by
  apply PIC2.of_two_pairs (Eternal.algebraic _ _)
  intro a b c d r
  have hu := mem_algebraicCurvatureOperatorNonnegativeCone.mp hop 2 ![1,r] ![a,c] ![b,d]
  have he (v w z y : TangentSpace (𝓡 n) x) :
      tensor04StandardAt (metricAlgebraicCurvatureTensorAt G x).val v w y z =
        paperRm G x v w z y := by
    have ha := mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule G x)
    exact ha.anti_last v w y z
  simpa only [algebraicCurvatureOperatorQuadraticEval,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,he,one_mul,mul_one,← add_assoc] using hu

end Paper
end AncientKRF
end
