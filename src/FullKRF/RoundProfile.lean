import FullKRF.RoundAncient

/-! # A single normalized round metric and a single extinction time for the full ancient solution -/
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


open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open RealBackward DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
open Isotropic.Deform
variable [ConnectedSpace M] [CompactSpace M]
variable [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {B : Train F κ}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

theorem round_profile_of_strict_limit (c : Seed B)
    (h : LimitShrinker ((limit c).metric (-1)) κ)
    (hd : 3 ≤ n) (hu : StrictPIC2 ((limit c).metric (-1))) :
    ∃ (G : SmoothRiemannianMetric (𝓡 n) M) (T : ℝ) (hT : 0 < T),
      RoundModel G (1/(2*((n:ℝ)-1))) ∧ ∀ t (ht : t ≤ 0),
      F.S.metric t = scaleMetric (T-t) (sub_pos.mpr (ht.trans_lt hT)) G := by
  have ht : (-1:ℝ) < 0 := by norm_num
  have ha := B.sol.affine_of_parallel (parallel_of_strict_limit c h hd hu)
  obtain ⟨hf,hi⟩ := pinched_of_strict_limit c h hd hu ht
  have hn (y : M) : RealPropagation.RicNonneg (F.S.metric (-1)) y :=
    (B.sol.pic _ ht.le y).ricci y
  obtain ⟨R,hR⟩ := hf.constant hn (by omega)
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let r := 2*(R/n)
  have hp := (B.sol.compact_positive _ ht p).trans_eq (hR p)
  have hr : 0 < r := by unfold r; positivity
  let G := scaleMetric r hr (F.S.metric (-1))
  have he (x : M) (v w : TangentSpace (𝓡 n) x) :
      ricciTensor G x v w = 1/2 * G.inner x v w := by
    unfold G
    rw [ricciTensor_scaleMetric,scaleMetric_inner,hf.einstein (hn x),hR]
    unfold r
    ring
  have hsol := RicciShrinker.of_einstein
    (RiemannianMetricComplete.scaleMetric (F.complete _ ht.le) _ hr) he
  have hg := hsol.round_model hd (strict_iff.mp (hi.scale hr))
  let T := 1/r - 1
  have hm (t : ℝ) (htt : t ≤ 0) (x : M) (v w : TangentSpace (𝓡 n) x) :
      (F.S.metric t).inner x v w = (T-t) * G.inner x v w := by
    have h₁ := he x v w
    unfold G at h₁
    rw [ricciTensor_scaleMetric,ha.ricci ht.le,scaleMetric_inner] at h₁
    have h₂ := ha (-1) ht.le x v w
    rw [ha t htt]
    unfold T G
    rw [scaleMetric_inner]
    rw [show (1/r - 1 - t)* (r * (F.S.metric (-1)).inner x v w) =
      (1-r-t*r) * (F.S.metric (-1)).inner x v w by field_simp]
    linear_combination -(2+2*t) * h₁ - h₂
  have hT : 0 < T := by
    obtain ⟨E,hE⟩ := exists_orthonormal_basis G p
    let : NeZero (Module.finrank ℝ (TangentSpace (𝓡 n) p)) :=
      ⟨by rw [show Module.finrank ℝ (TangentSpace (𝓡 n) p) = n from finrank_euclideanSpace_fin]
          exact NeZero.ne _⟩
    have h₀ := (F.S.metric 0).pos p (E 0) (E.ne_zero 0)
    simpa only [hm 0 le_rfl,sub_zero,hE,ite_true,mul_one] using h₀
  refine ⟨G,T,hT,hg,fun t htt => ?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner,hm t htt]

end Paper
end AncientKRF
end
