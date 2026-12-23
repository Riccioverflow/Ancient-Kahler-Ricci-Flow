import KRFRank.ModelOperator
import KRFRank.OperatorFour
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRmAlgebra

/-! # Curvature operator and sectional curvature up to real Ricci rank four -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


open TwoPlanes Backward


theorem AncientFlow.KappaSolution.operator_small (h : F.KappaSolution J κ)
    (hd : n < 6) {t : ℝ} (ht : t ≤ 0) (x : M) :
    metricAlgebraicCurvatureTensorAt (F.S.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 n) := by
  obtain ⟨a,ha⟩ := Sphere.kahler_even (h.kahler t ht) x
  rcases (show n = 0 ∨ n = 2 ∨ n = 4 by omega) with hn|hn|hn
  · let : Subsingleton (EuclideanSpace ℝ (Fin n)) :=
      Module.finrank_zero_iff.mp (by simpa using hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 0)
    have hz (u v y z : TangentSpace (𝓡 n) x) :
        metricRm04StandardAt (F.S.metric t) x u v y z = 0 := by
      have hu : u = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin n)) _ _
      have he := paperRm_smul (F.S.metric t) x 0 u v y z
      rw [zero_smul,zero_mul] at he
      rw [hu]
      simpa [paperRm] using he
    rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
    intro m a v w
    simp only [hz,mul_zero,Finset.sum_const_zero,le_refl]
  · exact mem_curvatureOperatorNonnegativeCone_of_finrank_two
      (by simpa using hn) _ _ (h.curvature ht x).1
  exact h.operator_four hn ht x

theorem AncientFlow.KappaSolution.operator_of_rank_lt_six (h : F.KappaSolution J κ)
    {s : ℝ} (hs : s ≤ 0) {p : M} (hr : ricciRank (F.S.metric s) p < 6)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    metricAlgebraicCurvatureTensorAt (F.S.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 n) := by
  obtain ⟨_,k,c,B,_,_,_,hm⟩ := h.compact_model_of_rank_lt_six hs hr
  exact hm.operator_of_factor ht (B.solution.operator_small hr ht) x

theorem AncientFlow.KappaSolution.sectional_of_rank_lt_six (h : F.KappaSolution J κ)
    {s : ℝ} (hs : s ≤ 0) {p : M} (hr : ricciRank (F.S.metric s) p < 6)
    {t : ℝ} (ht : t ≤ 0) (x : M) (u v : TangentSpace (𝓡 n) x) :
    0 ≤ paperRm (F.S.metric t) x u v u v := by
  have ho := h.operator_of_rank_lt_six hs hr ht x
  rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff] at ho
  have hv := ho 1 (fun _ => 1) (fun _ => u) (fun _ => v)
  have k := (h.kahler t ht).identities x
  rw [k.skew u v]
  have he : 0 ≤ -paperRm (F.S.metric t) x u v v u := by simpa [paperRm] using hv
  rwa [k.pair] at he

end AncientKRF
end
