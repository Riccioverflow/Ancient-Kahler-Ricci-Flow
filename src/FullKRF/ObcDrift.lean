import FullKRF.ObcReaction
import KRFRank.PairCancel

/-! # Cancellation of the curvature drift at a contact pair -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology
variable [T2Space M] [BoundarylessManifold I M]

def overlapRate (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    {x : M} (u v : TangentSpace I x) : ℝ :=
  4 * g.inner x v u * ricciTensor g x v u +
  4 * g.inner x v (J x u) * ricciTensor g x v (J x u)

def massRate (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    {x : M} (u v : TangentSpace I x) : ℝ :=
  2 * ricciTensor g x u u * g.inner x v v +
  g.inner x u u * (2 * ricciTensor g x v v) + overlapRate g J u v

theorem inner_path (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun t => g.inner x (ricPath g x u t) (ricPath g x v t))
      (2 * ricciTensor g x u v) 0 := by
  let r := g.inner x (ricciSharp g x u) (ricciSharp g x v)
  have he : (fun t => g.inner x (ricPath g x u t) (ricPath g x v t)) =
      fun t : ℝ => g.inner x u v + t * (2 * ricciTensor g x u v) + t^2 * r := by
    funext t
    simp only [r,ricPath,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
      g.symm x u (ricciSharp g x v),inner_ricciSharp,ricciTensor_symm g x v u]
    ring
  rw [he]
  have hd := hasDerivAt_id' (0:ℝ)
  have hh := ((hd.mul_const (2 * ricciTensor g x u v)).const_add (g.inner x u v)).add
    ((hd.pow 2).mul_const r)
  refine hh.congr_deriv ?_
  norm_num

variable [I.Boundaryless] [CompleteSpace E]

theorem overlap_path (hk : IsKahler g J) (u v : Vx) :
    HasDerivAt (fun s => overlap g J (ricPath g x u s) (ricPath g x v s))
      (overlapRate g J u v) 0 := by
  have he (s : ℝ) : J x (ricPath g x u s) = ricPath g x (J x u) s := by
    rw [ricPath,map_add,map_smul,ricPath,Harnack.Steady.commute hk]
  simp only [overlap,he]
  refine (((inner_path g x v u).pow 2).add ((inner_path g x v (J x u)).pow 2)).congr_deriv ?_
  simp [ricPath,overlapRate]
  ring

theorem mass_path (hk : IsKahler g J) (u v : Vx) :
    HasDerivAt (fun s => mass g J (ricPath g x u s) (ricPath g x v s))
      (massRate g J u v) 0 := by
  refine (((length_path g x u).mul (length_path g x v)).add (overlap_path hk u v)).congr_deriv ?_
  simp [massRate,ricPath]

theorem drift_cancel (hk : IsKahler g J)
    (hm : test g J α δ u v = 0) (hb : ∀ a b : Vx, 0 ≤ test g J α δ a b) :
    ricciDrift g x (vec4 u (J x u) v (J x v)) =
      δ * massRate g J u v + α * overlapRate g J u v := by
  have hd := (((line_drift hk x u v).neg).add ((mass_path hk u v).const_mul δ)).add
    ((overlap_path hk u v).const_mul α)
  have h₀ (w : Vx) : ricPath g x w 0 = w := by simp [ricPath]
  have hs : IsLocalMin (fun s => test g J α δ (ricPath g x u s) (ricPath g x v s)) 0 := by
    filter_upwards with s
    rw [h₀,h₀,hm]
    exact hb _ _
  have h := hs.hasDerivAt_eq_zero hd
  linarith only [h]

end AncientKRF.Paper.Orthogonal
end
