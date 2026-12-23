import FullKRF.ChartTangent
import FullKRF.JetRiemann
import FullKRF.ComplexWeight
import FullKRF.JetComposition
import FullKRF.OverlapBounds

/-! # The normalized and model tangent structures in the same chart coordinates -/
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
open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {m : ℕ} {ε : ℝ} {x : M}


namespace ModelChart
omit [SigmaCompactSpace M]
variable (D : ModelChart G J x m κ ε) (z : D.C.U)

def referenceJet : Jet (Space n) where
  B := (D.C.reference.inner z).toBilinForm
  nn v := metric_inner_self_nonneg D.C.reference z v
  symm := D.C.reference.symm z
  J := J z.val
  R := operator G z.val

def modelJet : Jet (Space n) where
  B := (D.C.pulled.inner z).toBilinForm
  nn v := metric_inner_self_nonneg D.C.pulled z v
  symm := D.C.pulled.symm z
  J := Descent.cross D.C.φ (fun y => D.K y.val) z
  R := operator D.C.pulled z

theorem base_Q (v : Space n) :
    (D.referenceJet z).Q v = metricScalarAt G x * G.inner z.val v v := D.ref_metric z v v

theorem model_B (v w : Space n) :
    (D.modelJet z).B v w = D.H.inner (D.C.φ z).val (D.T z v) (D.T z w) :=
  (D.T_metric z v w).symm

theorem model_J (v : Space n) :
    D.T z ((D.modelJet z).J v) = D.K (D.C.φ z).val (D.T z v) :=
  (D.T z).apply_symm_apply _

theorem model_R (u v w : Space n) :
    D.T z ((D.modelJet z).R u v w) =
      operator D.H (D.C.φ z).val (D.T z u) (D.T z v) (D.T z w) := D.T_curv _ _ _ _

theorem metric_error (v : Space n) :
    |(D.modelJet z).Q v - (D.referenceJet z).Q v| ≤ (n:ℝ)*ε*(D.referenceJet z).Q v := by
  have hb (y : D.C.U) : D.C.errorSq y ≤ D.η^2 :=
    (le_add_of_nonneg_left (D.C.complexSq_nonneg _ _ _)).trans (D.error y)
  have h := D.C.quadratic hb z v
  rw [finrank_euclideanSpace_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left D.le (Nat.cast_nonneg n))
    ((D.referenceJet z).nn _))

theorem complex_error (v : Space n) :
    (D.referenceJet z).Q ((D.modelJet z).J v - (D.referenceJet z).J v) ≤
      ((n:ℝ)*ε)^2*(D.referenceJet z).Q v := by
  have hb : D.C.complexSq J D.K z ≤ D.η^2 :=
    (le_add_of_nonneg_right (D.C.errorSq_nonneg z)).trans (D.error z)
  have h := D.C.complex_weight z hb v
  rw [finrank_euclideanSpace_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) D.C.positive.le)
      (mul_le_mul_of_nonneg_left D.le (Nat.cast_nonneg n)) _) ((D.referenceJet z).nn _))

theorem curvature_error (h : Overlap.Small n m ε) (u v w : Space n) :
    (D.referenceJet z).Q ((D.modelJet z).R u v w - (D.referenceJet z).R u v w) ≤
      riemannDiffC 2 ε ε ^ 2 * (D.referenceJet z).Q u *
      (D.referenceJet z).Q v * (D.referenceJet z).Q w := by
  have he := D.jet_curv h.half h.dim z u v w
  rw [D.ref_curv] at he
  exact he

end ModelChart

end Paper
end AncientKRF
end
