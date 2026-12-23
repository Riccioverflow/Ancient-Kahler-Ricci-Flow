import FullKRF.PicLinear
import FullKRF.PicScale

/-! # Transport of curvature support inequalities by a homothety -/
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

omit [SigmaCompactSpace M]
variable {P : ℝ → ℝ → ℂ → Prop} {a c : ℝ}

theorem supports.transfer (h : supports P G a b c)
    {H : SmoothRiemannianMetric Iₙ M} {y : M} (L : Tx →ₗ[ℝ] TangentSpace Iₙ y)
    {r : ℝ} (hr : 0 < r)
    (hg : ∀ z w, H.inner x z w = r * G.inner y (L z) (L w))
    (hc : ∀ z w, ricciTensor H x z w = ricciTensor G y (L z) (L w))
    (hs : metricScalarAt H x = r⁻¹ * metricScalarAt G y)
    (hq : ∀ z w p q, metricRm04 H x (vec4 z w p q) =
      r * metricRm04 G y (vec4 (L z) (L w) (L p) (L q)))
    (hu : accepts P H u v) : upper H a b c u v ≤ 0 := by
  let D := fun z : Cx => (L z.1,L z.2)
  let f := Real.sqrt r
  have hf : f^2 = r := Real.sq_sqrt hr.le
  have hi (u v : Tx) : G.inner y (f • L u) (f • L v) = H.inner x u v := by
    simp only [hg,map_smul,smul_apply,smul_eq_mul]
    rw [← mul_assoc,← pow_two,hf]
  have hm (z : Cx) : mag G (f • D z) = mag H z := by
    simp only [mag,Prod.smul_fst,Prod.smul_snd,D,hi]
  have hb : bil G (starVec (f • D u)) (f • D v) = bil H (starVec u) v := by
    simp only [D,bil,starVec,Prod.smul_fst,Prod.smul_snd,map_neg,neg_apply,hi]
  have hh := h y (f • D u) (f • D v) (by rwa [accepts,hm,hm,hb])
  have hd (z : Cx) : rho G (f • D z) = r * rho H z := by
    simp only [D,rho,Prod.smul_fst,Prod.smul_snd,hc,map_smul,smul_apply,smul_eq_mul]
    rw [← hf]
    ring
  have hv : value (metricRm04 H x) u v = r * value (metricRm04 G y) (D u) (D v) := by
    simp only [value_real,combine,hq,D]
    ring
  have hw : value (metricRm04 G y) (f • D u) (f • D v) =
      r * value (metricRm04 H x) u v := by
    rw [hv,value_rm,value_rm,sec_scale,hf]
    ring
  rw [upper,hw,hd,hd] at hh
  apply nonpos_of_mul_nonpos_right _ hr
  unfold upper
  rw [hs]
  have he : r * (a * value (metricRm04 H x) u v + b * (rho H u + rho H v) +
      c * (r⁻¹ * metricScalarAt G y)) =
      a * (r * value (metricRm04 H x) u v) + b * (r * rho H u + r * rho H v) +
        c * metricScalarAt G y := by
    field_simp
  rwa [he]

end Deform

end Isotropic

end Paper
end AncientKRF
end
