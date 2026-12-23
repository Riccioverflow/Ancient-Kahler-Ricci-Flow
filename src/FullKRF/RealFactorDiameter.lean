import FullKRF.RealFlatModel
import FullKRF.RealModuli
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Diameter

/-! # The diameter of the normalized compact factor in Remark 2.8 -/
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

open DifferentialGeometry.Geometry.Comparison.BonnetMyers

theorem RealFactor.dim (N : RealFactor.{u} n) : n = 0 ∨ 2 ≤ n := by
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  by_contra! h
  have he : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  let : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.finrank_pos_iff.mp he
  obtain ⟨v,hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨x⟩ := (inferInstance : Nonempty N.X)
  have hz := FlatModel.ricci_zero (g := N.g)
    (metricRm04At_eq_zero_of_finrank_le_one N.g (by rw [finrank_euclideanSpace_fin]; omega))
    x v v
  rw [metricRicciAt_apply_eq_ricciTensor,N.einstein] at hz
  exact (mul_pos (by norm_num : (0:ℝ) < 1/2) (N.g.pos x v hv)).ne' hz

theorem RealFactor.diameter (N : RealFactor.{u} n) (x y : N.X) :
    riemannianEDistOf N.g x y ≤ ENNReal.ofReal (Real.sqrt (2*((n:ℝ)-1)) * Real.pi) := by
  rcases N.dim with hn | hn
  · let : Subsingleton N.X := singleton_of_dim_zero hn
    rw [Subsingleton.elim x y,riemannianEDistOf_self]
    exact bot_le
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 N.X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : T2Space (TangentBundle (𝓡 n) N.X) := inferInstance
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hp := sub_pos.mpr hn'
  let K := (2*((n:ℝ)-1))⁻¹
  have hk : 0 < K := by unfold K; positivity
  have hr : RicciBoundedBelow N.g
      (((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)):ℝ)-1) * K) := by
    intro p v
    rw [N.einstein,finrank_euclideanSpace_fin]
    apply le_of_eq
    unfold K
    field_simp
  have he : Real.sqrt (2*((n:ℝ)-1)) * Real.pi = Real.pi / Real.sqrt K := by
    unfold K
    rw [Real.sqrt_inv,div_inv_eq_mul,mul_comm]
  rw [he]
  exact bonnet_myers_pairwise_edist_le_of_complete_metric N.g
    (RiemannianMetricComplete.of_compact _) hd hk hr x y

end Paper
end AncientKRF
end
