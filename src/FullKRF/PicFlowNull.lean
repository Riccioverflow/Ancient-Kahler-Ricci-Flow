import FullKRF.PicNullRow

/-! # Sharp reaction, horizontal Laplacian and curvature rows on null planes of the ancient flow -/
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

variable [NeZero n]

theorem flow_null_values (h : WeakPIC2 F) (ht : t < 0) (hz : sec (gₜ) u v = 0) :
    value (curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x) u v = 0 ∧
    value (roughLap0SField (gₜ) (metricRm04 (gₜ)) x) u v = 0 := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let D := fun (_ _ : ℝ) (_ : ℂ) => True
  have hs (r : ℝ) (hr : r ≤ t) : supports D (F.S.metric r) 1 0 0 := by
    intro y z w _
    simpa only [upper,value_rm,one_mul,zero_mul,add_zero,neg_nonpos] using
      sec_nonneg (h r (hr.trans ht.le) y) z w
  have hp : accepts D (gₜ) u v := trivial
  have hm : upper (gₜ) 1 0 0 u v = 0 := by rw [upper,value_rm,hz]; ring
  have hl := spatial_bound ht (hs t le_rfl) hp hm
  have hq := time (F := F) ht ((h _ ht.le x).ricci x) hp hm (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hs r (show r < t from hr).le)
  have hn : 0 ≤ 2 * value (curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x) u v := by
    obtain ⟨E,he⟩ := exists_orthonormal_basis (gₜ) x
    obtain ⟨z,rfl⟩ := lift_onto he u
    obtain ⟨w,rfl⟩ := lift_onto he v
    have hc : (coordinates (gₜ) E).PositiveCone := by
      intro j k
      rw [← sec_lift]
      exact sec_nonneg (h t ht.le x) _ _
    rw [← value_reaction he]
    rw [sec_lift] at hz
    exact Form.reaction_at_zero_nonneg hc hz
  simp only [spatial,source,one_mul,mul_zero,mul_one,zero_mul,add_zero] at hl hq
  constructor <;> linarith only [hl,hq,hn]

theorem flow_null (h : WeakPIC2 F) (ht : t < 0) (hz : sec (gₜ) u v = 0) (a b : Cx) :
    extendCurvature (paperRm (gₜ) x) (starVec u) (starVec v) a b = 0 := by
  have hh := (flow_null_values h ht hz).1
  obtain ⟨E,he⟩ := exists_orthonormal_basis (gₜ) x
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  obtain ⟨p,rfl⟩ := lift_onto he a
  obtain ⟨q,rfl⟩ := lift_onto he b
  have hc : (coordinates (gₜ) E).PositiveCone := by
    intro j k
    rw [← sec_lift]
    exact sec_nonneg (h t ht.le x) _ _
  have hr : (coordinates (gₜ) E).reaction z w ≤ 0 := by
    rw [value_reaction he,hh,mul_zero]
  rw [sec_lift] at hz
  simpa only [coordinates,frame,lift_star] using Form.null_row hc hz hr p q

end Deform

end Isotropic

end Paper
end AncientKRF
end
