import FullKRF.ShrinkAncient
import FullKRF.PicPrinciple
import FullKRF.PicHomothety

/-! # The support inequality on a complete weakly PIC₂ shrinking soliton -/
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
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open Isotropic Isotropic.Deform
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Metric.TensorInner
namespace RicciShrinker
variable {f : C^∞⟮𝓡 n,M;ℝ⟯} [ConnectedSpace M]

theorem past_supports [T2Space (TangentBundle (𝓡 n) M)]
    (h : RicciShrinker G f) {P : ℝ → ℝ → ℂ → Prop} {a c : ℝ}
    (hp : supports P G a b c) (ht : t ≤ 0) : supports P (h.ancient.S.metric t) a b c := by
  let r := (1:ℝ)/2 + t
  have hr : r ∈ canonicalTimeDomain 1 := shifted_domain ht
  let φ := canonicalFlowDiffeomorph G f 1 h.complete h.equation (canonicalFlowParameter 1 r)
  change supports P (canonicalMetricFamily G f 1 h.complete h.equation r) a b c
  rw [canonicalMetricFamily_eq _ _ _ _ _ hr]
  intro x u v hu
  let L := (mfderiv (𝓡 n) (𝓡 n) φ x).toLinearMap
  refine hp.transfer (H := canonicalMetric G f 1 h.complete h.equation hr)
    (x := x) (y := φ x) (u := u) (v := v) L (r := 1-1*r) hr ?_ ?_ ?_ ?_ hu
  · intro z w
    rw [canonicalMetric_inner,← canonicalFlowDiffeomorph_apply]
    rfl
  · intro z w
    rw [canonicalMetric_ricciTensor,← canonicalFlowDiffeomorph_apply]
    rfl
  · rw [canonicalMetric_scalar,← canonicalFlowDiffeomorph_apply]
  intro z w p q
  have hv : (fun i => L (vec4 (I := 𝓡 n) z w p q i)) = vec4 (L z) (L w) (L p) (L q) := by
    funext i
    fin_cases i <;> rfl
  rw [canonicalMetric_metricRm04,smul_eq_mul]
  exact congrArg (fun m => (1-1*r) * metricRm04 G (φ x) m) hv

theorem inward [NeZero n] (h : RicciShrinker G f) (hp : ∀ x, PIC2 (paperRm G x)) :
    Inward G := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  rw [← h.ancient_slice]
  apply inward_of_past (by norm_num)
  · rw [h.ancient_slice]
    exact fun x => (hp x).ricci x
  intro P a b c hs t ht
  rw [h.ancient_slice] at hs
  exact h.past_supports hs (ht.trans (by norm_num))

end RicciShrinker

end Paper
end AncientKRF
end
