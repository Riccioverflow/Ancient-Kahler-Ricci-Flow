import FullKRF.ScaleFactors
import FullKRF.SpreadVolume

/-! # Full noncollapsing on each ancient Type-I factor -/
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
open Factor

theorem ScaleVolume.noncollapsed [ConnectedSpace M] (h : ScaleVolume F κ)
    (hd : 0 < n) (hr : RealPropagation.Nonneg F) (hi : F.IsTypeI) :
    ∃ c : ℝ, F.Noncollapsed c := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  obtain ⟨D,hD,hb⟩ := ScalarSpread.balls hr hi
  have hk := h.1
  refine ⟨min κ (κ/D),fun t ht => ⟨by positivity,fun p r hp hs => ?_⟩⟩
  rw [finrank_euclideanSpace_fin]
  change _ ≤ vol (F.S.metric t) p r
  rcases le_total (r^2) (1-t) with hsmall|hbig
  · exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _).trans
      (h.2 t ht p r hp hsmall)
  have hv := (h.2 (t-r^2) (by nlinarith) p r hp (by linarith)).trans (hb t ht r hp hbig p hs)
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _) ?_
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hD).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ENNReal.ofReal_mul hD.le,mul_div_cancel₀ _ hD.ne']
  exact hv

theorem RealLeaf.kappa (P : RealLeaf.{u} n) (hd : 0 < n) (h : ScaleVolume P.flow κ) :
    ∃ c : ℝ, RealKappa P.flow c := by
  obtain ⟨_,hn⟩ := h.noncollapsed hd P.pic.nonneg P.typeI
  exact ⟨_,realKappa_of_typeI P.pic P.typeI hn⟩

/-- The scalar test in Definition 2.1(ii) holds on both factors at every
admissible radius, including radii larger than the Type-I scale. -/
theorem FlowSplit.kappa (S : FlowSplit F) (h : RealKappa F κ) (hi : F.IsTypeI) :
    (∃ a : ℝ, RealKappa S.A.flow a) ∧ (∃ b : ℝ, RealKappa S.B.flow b) := by
  obtain ⟨⟨_,ha⟩,⟨_,hb⟩⟩ := S.scaleVolume h hi
  exact ⟨S.A.kappa S.left ha,S.B.kappa S.right hb⟩

end Paper
end AncientKRF
end
