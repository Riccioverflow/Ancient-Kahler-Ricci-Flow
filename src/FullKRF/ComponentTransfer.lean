import FullKRF.DirectionLimits

/-! # Trace the complex structure and all three curvature inputs through the same limiting component -/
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

variable {n : ℕ} {κ b t : ℝ}

open CurvatureTrace Rigidity
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open PointedFactor

namespace Rigidity.Jet
variable {d k : ℕ} {A : PointedFactor.{u} d κ} {C : PointedFactor.{u} k b}
    
open TensorNorm

variable {g h : ℕ → Jet (Space n)} {r a : ℕ → ℝ} {l : Filter ℕ}
    (U : ∀ i, Direction (g i) A (r i)) (W : ∀ i, Direction (h i) C (a i))
    {f : Space d →ₗ[ℝ] Space k} {bwd : Space k →ₗ[ℝ] Space d}
    {s : ℝ}


theorem scaled_limit {x y z : ℕ → Space d} {u v w : Space d} (A : PointedFactor.{u} d κ)
    (hs : Tendsto r l (𝓝 s)) (hx : Tendsto x l (𝓝 u))
    (hy : Tendsto y l (𝓝 v)) (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => r i • A.curv (x i) (y i) (z i)) l (𝓝 (s • A.curv u v w)) :=
  hs.smul (apply_tendsto (apply_tendsto (apply_tendsto
    (tendsto_const_nhds (x := A.curv)) hx) hy) hz)

variable [l.NeBot]

theorem hol_limit (H : Related g h l) (hf : Converges U W f l) (x : Space d) :
    f (A.complex x) = C.complex (f x) := by
  apply projected_eq W (H.symm.hol _ ((H.bounded _).mp (lift_bounded U l x)))
  · exact (apply_tendsto hf (tendsto_const_nhds (x := A.complex x))).congr'
      (Eventually.of_forall fun i => by rw [Direction.component_apply,(U i).lift_J])
  · exact (apply_tendsto (tendsto_const_nhds (x := C.complex))
      (apply_tendsto hf (tendsto_const_nhds (x := x)))).congr'
        (Eventually.of_forall fun i => ((W i).proj_J _).symm)

theorem component_transfer (H : Related g h l) (hf : Converges U W f l)
    (hs : Tendsto r l (𝓝 s)) (ht : Tendsto a l (𝓝 t))
    {u v : ℕ → Space n} (hu : Bounded g l u) (hv : Bounded g l v)
    {x y : Space d} {x' y' : Space k}
    (hx : Tendsto (fun i => (U i).P (u i)) l (𝓝 x))
    (hy : Tendsto (fun i => (U i).P (v i)) l (𝓝 y))
    (hx' : Tendsto (fun i => (W i).P (u i)) l (𝓝 x'))
    (hy' : Tendsto (fun i => (W i).P (v i)) l (𝓝 y')) (z : Space d) :
    f (s • A.curv x y z) = t • C.curv x' y' (f z) := by
  have hn := H.symm.curv u v _ ((H.bounded _).mp hu) ((H.bounded _).mp hv)
    ((H.bounded _).mp (lift_bounded U l z))
  apply projected_eq W hn
  · exact (apply_tendsto hf (scaled_limit A hs hx hy (tendsto_const_nhds (x := z)))).congr'
      (Eventually.of_forall fun i => congrArg (W i).P ((U i).inclusion _ _ _).symm)
  · exact (scaled_limit C ht hx' hy'
      (apply_tendsto hf (tendsto_const_nhds (x := z)))).congr'
        (Eventually.of_forall fun i => ((W i).projection _ _ _).symm)

end Rigidity.Jet

end Paper
end AncientKRF
end
