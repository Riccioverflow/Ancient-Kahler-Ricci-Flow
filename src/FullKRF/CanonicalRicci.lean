import FullKRF.RicNonneg

/-! # A fixed Ricci tensor and pointwise trace bounds for affine ancient solutions -/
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

/-- The evolution law of a symmetric model in its time-independent coordinates. -/
def AffineEvolution (F : AncientFlow (𝓡 n) M) : Prop :=
  ∀ t ≤ 0, ∀ x (v w : TangentSpace (𝓡 n) x),
    (F.S.metric t).inner x v w = (F.S.metric 0).inner x v w -
      2*t * ricciTensor (F.S.metric 0) x v w

namespace AffineEvolution
variable (h : AffineEvolution F)
include h

theorem ricci (ht : t ≤ 0) (x : M) (v w : TangentSpace (𝓡 n) x) :
    ricciTensor (F.S.metric t) x v w = ricciTensor (F.S.metric 0) x v w := by
  let a := (F.S.metric 0).inner x v w
  let c := -2 * ricciTensor (F.S.metric 0) x v w
  have he (s : ℝ) (hs : s ≤ 0) : (F.S.metric s).inner x v w = a + s*c := by
    rw [h s hs]
    unfold a c
    ring
  have hd : HasDerivAt (fun s => a+s*c) c t := by
    simpa using ((hasDerivAt_id' t).mul_const c).const_add a
  have hu : HasDerivWithinAt (fun s => (F.S.metric s).inner x v w) c (Iic 0) t :=
    hd.hasDerivWithinAt.congr_of_mem he ht
  have eq := ((F.equation t ht x v w).derivWithin (uniqueDiffOn_Iic 0 t ht)).symm.trans
    (hu.derivWithin (uniqueDiffOn_Iic 0 t ht))
  rw [metricRicciAt_apply_eq_ricciTensor] at eq
  unfold c at eq
  linarith

theorem nonneg : RealPropagation.Nonneg F := by
  intro t ht x v
  rw [metricRicciAt_apply_eq_ricciTensor,h.ricci ht]
  by_contra! hneg
  let r := ricciTensor (F.S.metric 0) x v v
  let q := (F.S.metric 0).inner x v v
  have hn : r < 0 := hneg
  have hq : 0 ≤ q := metric_inner_self_nonneg _ _ _
  have hs : (q+1)/r ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hn.le
  have hp := metric_inner_self_nonneg (F.S.metric ((q+1)/r)) x v
  rw [h _ hs] at hp
  change 0 ≤ q - 2 * ((q+1)/r) * r at hp
  rw [mul_assoc,div_mul_cancel₀ _ hn.ne] at hp
  linarith

theorem pointwise (ht : t < 0) (x : M) (v : TangentSpace (𝓡 n) x) :
    2*(-t) * ricciTensor (F.S.metric t) x v v ≤ (F.S.metric t).inner x v v := by
  rw [h.ricci ht.le,h _ ht.le]
  linarith only [metric_inner_self_nonneg (F.S.metric 0) x v]

end AffineEvolution

end Paper
end AncientKRF
end
