import FullKRF.SphereReflection
import FullKRF.SmithReturn
import FullKRF.SmithSphere
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Bounded returns of geodesics on symmetric spaces homeomorphic to spheres -/
noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace AncientKRF
namespace Paper
namespace RoundSphere
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
  [IsRiemannianManifold (𝓡 n) X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X => TangentSpace (𝓡 n) x)]
  [CompactSpace X] [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
  (g : SmoothRiemannianMetric (𝓡 n) X) (hE : IsMetricNorm g)

include hE
local notation "geo" => intrinsicGeodesic g hE
local notation "En" => EuclideanSpace ℝ (Fin n)

open DifferentialGeometry.Geometry.Metric.Coordinates
open Smith.Doubling

structure Pole
    (p q : X) (s : X ≃ₘ⟮𝓡 n,𝓡 n⟯ X) (R B : ℝ) : Prop where
  symm : GlobalSymmetry g
  pos : 0 < R
  other : q ≠ p
  fix : s q = q
  fixed : ∀ x, s x = x → x = p ∨ x = q
  rev : ∀ v : TangentSpace (𝓡 n) p, ∀ t, s (geo p v t) = geo p v (-t)
  short : ∀ v : TangentSpace (𝓡 n) p, Real.sqrt (g.inner p v v) ≤ R →
    dist p (geo p v 1) = Real.sqrt (g.inner p v v)
  returns : ∀ v : TangentSpace (𝓡 n) p, Real.sqrt (g.inner p v v) = 1 →
    ∃ a ∈ Icc R B, geo p v a = p

theorem pole (hg : GlobalSymmetry g) (e : X ≃ₜ Smith.StdSphere n) (p : X) :
    ∃ q s R B, Pole g hE p q s R B := by
  obtain ⟨s,hp,hi,hd,hs⟩ := hg p
  obtain ⟨q,hq,hfix⟩ := Smith.second e s.continuous hi hp
  obtain ⟨D,hD,hu⟩ := Conjugacy.Motion.uniform_minimizing g hE
  let R := D/2
  have hr : 0 < R := half_pos hD
  have hl : R ≤ D := half_le_self hD.le
  have hex (x : X) (hx : dist x p < R) : dist x (s x) = 2 * dist x p := by
    obtain ⟨v,hv,he⟩ := Conjugacy.Motion.minimizing_vector g hE p x
    change geo p v 1 = x at hv
    rw [dist_comm] at hx
    have hb : Real.sqrt (g.inner p ((2:ℝ) • v) ((2:ℝ) • v)) ≤ D := by
      rw [sqrt_inner_smul,abs_of_pos (by norm_num : (0:ℝ) < 2),he]
      exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp hx.le
    have hf := hu p _ hb
    rw [expMapIntrinsic_def,intrinsicGeodesic_smul,sqrt_inner_smul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),he] at hf
    rw [← hv,reflect g hE hp hd hs,dist_shift g hE hg,show (1:ℝ) - -1 = 2 by norm_num,
      dist_comm,hf,hv,dist_comm x p]
  have his : ∀ᶠ y in 𝓝 p, s y = y → y = p := by
    filter_upwards [_root_.Metric.ball_mem_nhds p hr] with y hy
    intro he
    have h := hex y hy
    rw [he,dist_self] at h
    exact dist_eq_zero.mp (by linarith)
  have hf (x : X) (h : s x = x) : x = p ∨ x = q :=
    or_iff_not_imp_left.mpr (Smith.unique_other e s.continuous hi hp hfix hq his h)
  obtain ⟨r,m⟩ := mirror s.continuous hr hex hf
  obtain ⟨B,hB⟩ := bounded_return m
  refine ⟨q,s,R,B,hg,hr,hq,hfix,hf,reflect g hE hp hd hs,fun v hv =>
    hu p v (hv.trans hl),?_⟩
  intro v hv
  apply hB
  refine ⟨intrinsicGeodesic_continuous g hE p v,dist_shift g hE hg p v,
    reflect g hE hp hd hs v,?_⟩
  intro t ht
  have h : Real.sqrt (g.inner p (t • v) (t • v)) = |t| := by rw [sqrt_inner_smul,hv,mul_one]
  have hm := hu p _ (h.trans_le (ht.trans hl))
  rw [expMapIntrinsic_def,intrinsicGeodesic_smul,h,dist_comm] at hm
  exact hm

end RoundSphere

end Paper
end AncientKRF
end
