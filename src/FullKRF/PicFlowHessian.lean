import FullKRF.PicFlowNull
import KRFRank.UnitFrame

/-! # Second spatial derivatives along every horizontal direction vanish on a null plane -/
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

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

theorem null_second_unit [NeZero n] (h : WeakPIC2 F) (ht : t < 0)
    (hz : sec (gₜ) u v = 0) (w : Tx) (hw : (gₜ).inner x w w = 1) :
    combine (hess4 (gₜ) x w) u v = 0 := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨e,i,he,rfl⟩ := through_unit hw
  have hs : supports (fun _ _ _ => True) (gₜ) 1 0 0 := by
    intro y z w _
    simpa only [upper,value_rm,one_mul,zero_mul,add_zero,neg_nonpos] using
      sec_nonneg (h t ht.le y) z w
  have hb (j : Fin rnk) : combine (hess4 (gₜ) x (e j)) u v ≤ 0 := by
    have hh := hess_bound (F.complete t ht.le) (scalar_regular F ht x) hs
      (show accepts (fun _ _ _ => True) (gₜ) u v from trivial)
      (by rw [upper,value_rm,hz]; ring) (e j)
    simpa only [hess,one_mul,zero_mul,add_zero] using hh
  have hc := (flow_null_values h ht hz).2
  rw [value_real] at hc
  unfold roughLap0SField covDiv0SField at hc
  have hh : ∑ j, combine (hess4 (gₜ) x (e j)) u v = 0 := by
    simp only [combine,metricTraceFirstTwoField_apply_orthonormal_basis _ e he,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib] at hc
    exact hc
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hb j)).mp hh i (Finset.mem_univ _)

omit [SigmaCompactSpace M] in
theorem hess4_scale (G : SmoothRiemannianMetric Iₙ M) (w a b c d : Tx) (s : ℝ) :
    hess4 G x (s • w) a b c d = s * (s * hess4 G x w a b c d) := by
  let W := metricNabla0S G (metricNabla0S G (metricRm04 G)) x
  let V := vec4 (I := Iₙ) a b c d
  have hl (u v : Tx) : metricTraceInput (I := Iₙ) (s • u) v V =
      Function.update (metricTraceInput u v V) 0 (s • u) := by
    funext i; fin_cases i <;> rfl
  have hr (u v : Tx) : metricTraceInput (I := Iₙ) u (s • v) V =
      Function.update (metricTraceInput u v V) 1 (s • v) := by
    funext i; fin_cases i <;> rfl
  change W (metricTraceInput (s • w) (s • w) V) = s * (s * W (metricTraceInput w w V))
  have e₁ (v : Tx) : Function.update (metricTraceInput w v V) 0 w =
      metricTraceInput w v V := by funext i; fin_cases i <;> rfl
  have e₂ : Function.update (metricTraceInput w w V) 1 w =
      metricTraceInput w w V := by funext i; fin_cases i <;> rfl
  rw [hl,W.map_update_smul,e₁,hr,W.map_update_smul,e₂]
  rfl

theorem null_second [NeZero n] (h : WeakPIC2 F) (ht : t < 0)
    (hz : sec (gₜ) u v = 0) (w : Tx) :
    combine (hess4 (gₜ) x w) u v = 0 := by
  have he (s : ℝ) : combine (hess4 (gₜ) x (s • w)) u v =
      s^2 * combine (hess4 (gₜ) x w) u v := by
    simp only [combine,hess4_scale]
    ring
  by_cases hw : w = 0
  · simpa [hw] using he 0
  obtain ⟨s,hs,hs'⟩ := Orthogonal.exists_unit_scale (gₜ) hw
  have hh := null_second_unit h ht hz _ hs'
  rw [he] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs.ne')

end Deform

end Isotropic

end Paper
end AncientKRF
end
