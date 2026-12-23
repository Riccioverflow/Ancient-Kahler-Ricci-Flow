import FullKRF.ScaleVolume
import FullKRF.RealDecomposition

/-! # Type-I volume ratios pass to both real factors -/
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

theorem RealLeaf.upper_volume (P : RealLeaf.{u} n) (hd : 0 < n)
    (ht : t ≤ 0) (x : P.X) {r : ℝ} (hr : 0 < r) :
    vol (P.flow.S.metric t) x r ≤ ENNReal.ofReal (unitVol n * r^n) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let : IsManifold (𝓡 n) 1 P.X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace P.X := Manifold.metrizableSpace (𝓡 n) P.X
  let : T3Space P.X := inferInstance
  let : T2Space (TangentBundle (𝓡 n) P.X) := inferInstance
  have he := bishop (P.flow.S.metric t) (P.flow.complete t ht) (by
    intro y v
    rw [zero_mul,← metricRicciAt_apply_eq_ricciTensor]
    exact P.pic.nonneg t ht y v) x hr
  rwa [finrank_euclideanSpace_fin] at he

theorem FlowSplit.volume (S : FlowSplit F) (h : ScaleVolume F κ) :
    ScaleVolume S.A.flow (κ / unitVol S.l) ∧
    ScaleVolume S.B.flow (κ / unitVol S.k) := by
  have hv (t : ℝ) (ht : t ≤ 0) (x : S.A.X) (y : S.B.X) (r : ℝ) (hr : 0 < r)
      (hr' : r^2 ≤ 1-t) :
      ENNReal.ofReal κ * ENNReal.ofReal r ^ (S.k + S.l) ≤
        vol (S.A.flow.S.metric t) x r * vol (S.B.flow.S.metric t) y r := by
    refine le_trans ?_ (product_ball _ _ x y r)
    rw [← S.metric t ht,S.dim,vol,Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross]
    exact h.2 t ht _ r hr hr'
  constructor
  · refine ⟨div_pos h.1 (unitVol_pos _),fun t ht x r hr hs => ?_⟩
    let y := Classical.arbitrary S.B.X
    exact cancel_factor h.1 (unitVol_pos _) hr (hv t ht x y r hr hs)
      (S.B.upper_volume S.right ht y hr)
  · refine ⟨div_pos h.1 (unitVol_pos _),fun t ht y r hr hs => ?_⟩
    let x := Classical.arbitrary S.A.X
    have hl := hv t ht x y r hr hs
    rw [Nat.add_comm,mul_comm (vol _ x _)] at hl
    exact cancel_factor h.1 (unitVol_pos _) hr hl (S.A.upper_volume S.left ht x hr)

theorem FlowSplit.scaleVolume (S : FlowSplit F) (h : RealKappa F κ) (hi : F.IsTypeI) :
    (∃ a : ℝ, ScaleVolume S.A.flow a) ∧ (∃ b : ℝ, ScaleVolume S.B.flow b) := by
  obtain ⟨_,hc⟩ := h.scaleVolume hi
  exact ⟨⟨_,(S.volume hc).1⟩,⟨_,(S.volume hc).2⟩⟩

end Paper
end AncientKRF
end
