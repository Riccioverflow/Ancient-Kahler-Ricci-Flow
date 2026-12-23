import KRFRank.PairRange
import KRFRank.ParametricRange

/-! # Local parametrization of the unit sphere of pairs over a fixed point -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace TwoPlanes
open Harnack.Local
open Harnack Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {x : M} {u v : TangentSpace I x}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false


variable {Y : Type*}

def normalPair (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x) : ℝ :=
  (Real.sqrt (weight g x u v))⁻¹

omit [I.Boundaryless] [BoundarylessManifold I M] [FiniteDimensional ℝ E] [CompleteSpace E]
    [T2Space M] in
theorem normalPair_sq (hw : 0 < weight g x u v) :
    (normalPair g x u v)^2 = (weight g x u v)⁻¹ := by
  rw [normalPair,inv_pow,Real.sq_sqrt hw.le]

omit [I.Boundaryless] [BoundarylessManifold I M] [FiniteDimensional ℝ E] [CompleteSpace E]
    [T2Space M] in
theorem normalPair_unit (hw : 0 < weight g x u v) :
    weight g x (normalPair g x u v • u) (normalPair g x u v • v) = 1 := by
  rw [weight_scale,normalPair_sq hw,inv_mul_cancel₀ hw.ne']

def pairFiber (g : SmoothRiemannianMetric I M) (x : M)
    (V : TangentSpace I x → TangentSpace I x → Y) : Set Y :=
  {y | ∃ u v, weight g x u v = 1 ∧ V u v = y}

omit [I.Boundaryless] [BoundarylessManifold I M] [FiniteDimensional ℝ E] [CompleteSpace E]
    [T2Space M] in
theorem pairFiber_param (g : SmoothRiemannianMetric I M) (x : M)
    (V : TangentSpace I x → TangentSpace I x → Y) {L : E →ₗ[ℝ] TangentSpace I x}
    (hL : Function.Bijective L) :
    pairFiber g x V = (fun z : E × E =>
      let r := normalPair g x (L z.1) (L z.2)
      V (r • L z.1) (r • L z.2)) '' Metric.sphere 0 1 := by
  ext y
  constructor
  · rintro ⟨u,v,h,rfl⟩
    obtain ⟨a,rfl⟩ := hL.2 u
    obtain ⟨d,rfl⟩ := hL.2 v
    have hn : (a,d) ≠ (0 : E × E) := by
      intro hz
      have ha : a = 0 := congrArg Prod.fst hz
      have hd : d = 0 := congrArg Prod.snd hz
      simp [ha,hd,weight] at h
    let r := ‖(a,d)‖⁻¹
    have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
    refine ⟨r • (a,d),by rw [Metric.mem_sphere,dist_zero_right]; exact norm_smul_inv_norm hn,?_⟩
    change V (normalPair g x (L (r • a)) (L (r • d)) • L (r • a))
      (normalPair g x (L (r • a)) (L (r • d)) • L (r • d)) = _
    rw [map_smul,map_smul,normalPair,weight_scale,h,mul_one,Real.sqrt_sq hr.le,
      inv_smul_smul₀ hr.ne', inv_smul_smul₀ hr.ne']
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,_,normalPair_unit (weight_frame_pos g x (L := L) hL.1 hz),rfl⟩

end TwoPlanes
end AncientKRF
end
