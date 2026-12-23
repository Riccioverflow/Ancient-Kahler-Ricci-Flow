import KRFRank.PairOrthogonal

/-! # Homogeneous normalization of bivector tests -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Set Metric

def pairValues (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) : Set ℝ :=
  {c | ∃ u v, weight g x u v = 1 ∧ onPair J x u v (metricRm04 g x) = c}

def score (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  onPair J x u v (metricRm04 g x) / weight g x u v ^ 2

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem weight_pos_iff : 0 < weight g x u v ↔ u ≠ 0 ∨ v ≠ 0 := by
  constructor
  · contrapose!
    rintro ⟨rfl,rfl⟩
    simp [weight]
  · intro hh
    rcases hh with hu|hv
    · by_cases hz : v = 0
      · simpa [weight,hz] using g.pos x u hu
      exact add_pos (g.pos x u hu) (g.pos x v hz)
    by_cases hz : u = 0
    · simpa [weight,hz] using g.pos x v hv
    exact add_pos (g.pos x u hz) (g.pos x v hv)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem weight_scale (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x) (r : ℝ) :
    weight g x (r • u) (r • v) = r^2 * weight g x u v := by
  simp only [weight,map_smul,smul_apply,smul_eq_mul]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem onPair_scale (J : TangentJ I M) (x : M) (u v : TangentSpace I x)
    (A : T₄ x) (r : ℝ) :
    onPair J x (r • u) (r • v) A = r^4 * onPair J x u v A := by
  simp only [onPair,pair_scale]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem score_mem (J : TangentJ I M) (h : 0 < weight g x u v) :
    score g J x u v ∈ pairValues g J x := by
  let r := (Real.sqrt (weight g x u v))⁻¹
  have hr : r^2 = (weight g x u v)⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt h.le]
  refine ⟨r • u,r • v,?_,?_⟩
  · rw [weight_scale,hr,inv_mul_cancel₀ h.ne']
  rw [onPair_scale,show r^4 = (r^2)^2 by ring,hr,inv_pow,score,div_eq_mul_inv,mul_comm]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem weight_frame_pos (g : SmoothRiemannianMetric I M) (x : M)
    {L : E →ₗ[ℝ] TangentSpace I x} (hL : Function.Injective L)
    {z : E × E} (hz : z ∈ sphere 0 1) : 0 < weight g x (L z.1) (L z.2) := by
  rw [weight_pos_iff]
  by_contra! hn
  have he : z = 0 := Prod.ext (hL (hn.1.trans (map_zero L).symm))
    (hL (hn.2.trans (map_zero L).symm))
  simp [he] at hz

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem pairValues_param (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M)
    {L : E →ₗ[ℝ] TangentSpace I x} (hL : Function.Bijective L) :
    pairValues g J x = (fun z : E × E => score g J x (L z.1) (L z.2)) '' sphere 0 1 := by
  ext c
  constructor
  · rintro ⟨u,v,h,rfl⟩
    obtain ⟨a,rfl⟩ := hL.2 u
    obtain ⟨b,rfl⟩ := hL.2 v
    have hn : (a,b) ≠ (0 : E × E) := by
      intro hz
      have ha : a = 0 := congrArg Prod.fst hz
      have hb : b = 0 := congrArg Prod.snd hz
      simp [ha,hb,weight] at h
    let r := ‖(a,b)‖⁻¹
    have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
    refine ⟨r • (a,b),mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hn),?_⟩
    change score g J x (L (r • a)) (L (r • b)) = _
    rw [map_smul,map_smul,score,onPair_scale,weight_scale,h]
    field_simp
  rintro ⟨z,hz,rfl⟩
  exact score_mem J (weight_frame_pos g x hL.1 hz)

end AncientKRF.TwoPlanes
end
