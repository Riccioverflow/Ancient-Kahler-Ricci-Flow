import KRFRank.GradientChart

/-! # The Euclidean endomorphism with the two angular speeds as double eigenvalues -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {D : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞}

def standard : Module.Basis (Fin 4) ℝ Eu := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem standard_apply (i : Fin 4) : standard i = EuclideanSpace.single i (1:ℝ) :=
  by simp [standard]

theorem standard_inner (i j : Fin 4) :
    inner ℝ (standard i) (standard j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal i j

def rateMap (a b : ℝ) : Eu →L[ℝ] Eu :=
  (Matrix.toLin standard standard (Matrix.diagonal (rate a b))).toContinuousLinearMap

theorem rateMap_apply (a b : ℝ) (i : Fin 4) :
    rateMap a b (standard i) = rate a b i • standard i := by
  change Matrix.toLin standard standard (Matrix.diagonal (rate a b)) (standard i) = _
  rw [Matrix.toLin_self]
  simp [Matrix.diagonal_apply,ite_smul]

theorem rateMap_det (a b : ℝ) : (rateMap a b).det = a^2 * b^2 := by
  change LinearMap.det (Matrix.toLin standard standard (Matrix.diagonal (rate a b))) = _
  rw [LinearMap.det_toLin,Matrix.det_diagonal,Fin.prod_univ_four]
  norm_num [rate]
  ring

theorem standard_isometry (L : Eu →L[ℝ] Eu) (hw : WeightFrame g p e a b)
    (h : ∀ i, L (standard i) = (e i : Eu)) (v w : Eu) :
    g.inner p (L v) (L w) = inner ℝ v w := by
  have he (i : Fin 4) (w : Eu) : g.inner p (L (standard i)) (L w) = inner ℝ (standard i) w := by
    rw [← standard.sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul,h,hw.orth,inner_sum,real_inner_smul_right,standard_inner]
  rw [← standard.sum_repr v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    sum_inner,real_inner_smul_left,he]

end AncientKRF.Soliton
end
