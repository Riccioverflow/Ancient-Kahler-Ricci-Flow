import FullKRF.PicOpen
import FullKRF.PicScale
import FullKRF.PinchBackward

/-! # Naturality of strict curvature pinching under rescaling and pullback -/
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
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open DifferentialGeometry.RicciFlow

theorem Strict.pull {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] (h : Strict G s)
    (e : N ≃ₘ⟮Iₙ,Iₙ⟯ M) : Strict (pullbackMetricCross G e) s := by
  have he : localPullMetric G e e.isLocalDiffeomorph = pullbackMetricCross G e := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    rfl
  rw [← he]
  intro y u v hu
  let L := mfderiv Iₙ Iₙ e y
  let D := fun z : TangentSpace Iₙ y × TangentSpace Iₙ y => (L z.1,L z.2)
  have hz : Balanced G (D u) (D v) := by
    constructor
    · simpa only [D,L,mag,localPullMetric_inner] using hu.first
    · simpa only [D,L,mag,localPullMetric_inner] using hu.second
    simpa only [D,L,bil,starVec,localPullMetric_inner,map_neg,neg_apply] using hu.perp
  have hc : sec (localPullMetric G e e.isLocalDiffeomorph) u v = sec G (D u) (D v) := by
    simp only [D,L,sec,starVec,extendCurvature,extendPair,paperRm,
      metricRm04StandardAt_localPullMetric,map_neg]
  have hr (a : TangentSpace Iₙ y × TangentSpace Iₙ y) :
      rho (localPullMetric G e e.isLocalDiffeomorph) a = rho G (D a) := by
    rw [he]
    simp only [D,L,rho,ricciTensor_pullbackMetricCross]
  rw [pinch,hc,hr,hr,metricScalarAt_localPull]
  exact h _ _ _ hz

theorem Strict.scale (h : Strict G s) {r : ℝ} (hr : 0 < r) :
    Strict (scaleMetric r hr G) s := by
  intro y u v hu
  let f := Real.sqrt r
  let H := scaleMetric r hr G
  have hf : f^2 = r := Real.sq_sqrt hr.le
  have hi (a b : TangentSpace Iₙ y) : G.inner y (f • a) (f • b) = H.inner y a b := by
    simp only [H,scaleMetric_inner,map_smul,smul_apply,smul_eq_mul]
    rw [← mul_assoc,← pow_two,hf]
  have hm (z : TangentSpace Iₙ y × TangentSpace Iₙ y) : mag G (f • z) = mag H z := by
    simp only [mag,Prod.smul_fst,Prod.smul_snd,hi]
  have hb : bil G (starVec (f • u)) (f • v) = bil H (starVec u) v := by
    simp only [bil,starVec,Prod.smul_fst,Prod.smul_snd,map_neg,neg_apply,hi]
  have hz := h y (f • u) (f • v)
    ⟨(hm _).trans hu.first,(hm _).trans hu.second,hb.trans hu.perp⟩
  have hd (z : TangentSpace Iₙ y × TangentSpace Iₙ y) :
      rho G (f • z) = r * rho H z := by
    simp only [H,rho,Prod.smul_fst,Prod.smul_snd,ricciTensor_scaleMetric,map_smul,
      smul_apply,smul_eq_mul]
    rw [← hf]
    ring
  have hq (a b c d : TangentSpace Iₙ y) : paperRm H y a b c d = r * paperRm G y a b c d := by
    unfold H paperRm
    rw [eq_inner_riem,eq_inner_riem,scaleMetric_inner,← mul_neg]
    simp only [lcConn_scaleMetric]
  have hc : sec H u v = r * sec G u v := by
    simp only [sec,extendCurvature,extendPair,hq,Complex.ofReal_mul,Complex.add_re,
      Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.add_im,
      Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have he : pinch G s (f • u) (f • v) = r * pinch H s u v := by
    rw [pinch,pinch,hd,hd,sec_scale,hf,hc,show metricScalarAt H y =
      r⁻¹ * metricScalarAt G y from scalar_scale G hr y]
    field_simp
  rw [he] at hz
  exact pos_of_mul_pos_right hz hr.le

theorem strict_scale {r : ℝ} (hr : 0 < r) :
    Strict (scaleMetric r hr G) s ↔ Strict G s := by
  refine ⟨fun h => ?_,fun h => h.scale hr⟩
  have he : scaleMetric r⁻¹ (inv_pos.mpr hr) (scaleMetric r hr G) = G := by
    apply SmoothRiemannianMetric.ext_inner
    intro x a b
    rw [scaleMetric_inner,scaleMetric_inner,inv_mul_cancel_left₀ hr.ne']
  exact he ▸ h.scale (inv_pos.mpr hr)

end Deform

end Isotropic

end Paper
end AncientKRF
end
