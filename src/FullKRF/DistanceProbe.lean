import FullKRF.MotionFinite
import FullKRF.FactorDistance

/-! # Short squared distances detect every nonzero tangent vector -/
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
namespace DistanceCharts
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "Iₙ" => (𝓡 n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

def sqDist (G : SmoothRiemannianMetric Iₙ M) (z y : M) :=
  (riemannianEDistOf G y z).toReal ^ 2

omit [IsManifold (𝓡 n) ∞ M] [SigmaCompactSpace M] [T2Space M] in
theorem deriv_path {x : M} {γ : ℝ → M} (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hx : γ 0 = x)
    {f : M → ℝ} (hf : ContMDiffAt Iₙ Iᵣ ∞ f x)
    (hd : mfderiv Iₙ Iᵣ f x (mfderiv Iᵣ Iₙ γ 0 (1:ℝ)) = 0) :
    HasDerivAt (fun t => f (γ t)) 0 0 := by
  subst x
  have h := (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0:ℝ)
    (hγ.mdifferentiable (by simp) 0).hasMFDerivAt
  exact (hasMFDerivAt_iff_hasFDerivAt.mp h).hasDerivAt.congr_deriv hd

variable [ConnectedSpace M] [NeZero n]

theorem separates (G : SmoothRiemannianMetric Iₙ M) (hG : RiemannianMetricComplete G)
    (x : M) {U : Set M} (hu : U ∈ 𝓝 x)
    (v : TangentSpace Iₙ x) (hv : v ≠ 0) :
    ∃ z ∈ U, ContMDiffAt Iₙ Iᵣ ∞ (sqDist G z) x ∧
      mfderiv Iₙ Iᵣ (sqDist G z) x v ≠ 0 := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace Iₙ M
  let := inducedMetricSpace G
  let : CompleteSpace M := riemannianMetricComplete_iff_inducedMetricSpace.mp hG
  let : RiemannianBundle (fun x : M => TangentSpace Iₙ x) := ⟨G.toRiemannianMetric⟩
  obtain ⟨hi,hE,hc⟩ := inducedMetricSpace_riemannian G
  obtain ⟨R,hR,hmin⟩ := Conjugacy.Motion.minimizing_on_compact G hE
    (isCompact_singleton (x := x))
  obtain ⟨V,hV,hx,hs⟩ := Comparison.Distance.exists_open_contMDiff_riemannianEDistOf_sq G x
  obtain ⟨δ,hδ,hsub⟩ := _root_.Metric.mem_nhds_iff.mp (inter_mem hu (hV.mem_nhds hx))
  have h₀ := Real.sqrt_pos.mpr (G.pos x v hv)
  let a := min R (δ/2) / Real.sqrt (G.inner x v v)
  have ha : 0 < a := by unfold a; positivity
  let w := a • v
  let L := Real.sqrt (G.inner x w w)
  have hL : L = min R (δ/2) := by
    unfold L w
    simp only [map_smul,smul_apply,smul_eq_mul,← mul_assoc,← sq]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
    exact div_mul_cancel₀ _ h₀.ne'
  have hpos : 0 < L := hL.symm ▸ (show 0 < min R (δ/2) by positivity)
  let γ := intrinsicGeodesic G hE x w
  have hg := intrinsicGeodesic_contMDiff G hE x w
  have he : γ 0 = x := intrinsicGeodesic_zero G hE x w
  let z := γ 1
  have hz : dist x z = L := hmin x (mem_singleton x) w (hL.trans_le (min_le_left _ _))
  have hm : z ∈ U ∩ V := hsub (by
    rw [_root_.Metric.mem_ball,dist_comm,hz,hL]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
  have hf : ContMDiffAt Iₙ Iᵣ ∞ (sqDist G z) x :=
    (hs.contMDiffAt ((hV.prod hV).mem_nhds ⟨hx,hm.2⟩)).comp x
      (contMDiffAt_id.prodMk contMDiffAt_const)
  refine ⟨z,hm.1,hf,?_⟩
  intro hd
  have hv' : (mfderiv Iᵣ Iₙ γ 0 (1:ℝ) : EuclideanSpace ℝ (Fin n)) = w :=
    intrinsicGeodesic_mfderiv_zero G hE x w
  have hder := deriv_path (γ := γ) hg he hf (by rw [hv']; simp [w,hd])
  have hd' (y : M) : sqDist G z y = dist y z ^ 2 := by
    change (edist y z).toReal ^ 2 = _
    rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg]
  have hmax : IsLocalMax (fun s : ℝ => sqDist G z (γ s) - (L*(1-s))^2) 0 := by
    filter_upwards [Iic_mem_nhds zero_lt_one] with s hs'
    rw [hd',hd',he,hz,sub_zero,mul_one,sub_self,sub_nonpos]
    exact pow_le_pow_left₀ dist_nonneg (Geodesic.dist_intrinsicGeodesic_le_mul G hE x w hs') 2
  have hzero := hmax.hasDerivAt_eq_zero
    (hder.sub ((((hasDerivAt_id' (0:ℝ)).const_sub 1).const_mul L).pow 2))
  norm_num at hzero
  nlinarith only [hzero,sq_pos_of_pos hpos]

end DistanceCharts

end Paper
end AncientKRF
end
