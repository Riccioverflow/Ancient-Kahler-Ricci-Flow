import FullKRF.ComponentTransfer

/-! # A limiting pair of projected derivatives satisfies the full component identities -/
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




theorem lift_left (l : Filter ℕ) (x : Space d) :
    Tendsto (fun i => (U i).P ((U i).L x)) l (𝓝 x) :=
  tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((U i).left x).symm)

theorem Converges.at_point (hf : Converges U W f l) (x : Space d) :
    Tendsto (fun i => (W i).P ((U i).L x)) l (𝓝 (f x)) :=
  apply_tendsto hf tendsto_const_nhds

variable [l.NeBot]

def projectionLimit (H : Related g h l) (hf : Converges U W f l) (hb : Converges W U bwd l)
    (hs : Tendsto r l (𝓝 s)) (ht : Tendsto a l (𝓝 t)) :
    (A.atScale s).Projection (C.atScale t) where
  f := f
  g := bwd
  adjoint := adjoint_limit U W H hf hb
  identity := {
    inputs x y z := component_transfer U W H hf hs ht (lift_bounded U l x) (lift_bounded U l y)
      (lift_left U l x) (lift_left U l y) (hf.at_point U W x) (hf.at_point U W y) z
    output x y z := component_transfer U W H hf hs ht
      ((H.bounded _).mpr (lift_bounded W l x)) ((H.bounded _).mpr (lift_bounded W l y))
      (hb.at_point W U x) (hb.at_point W U y) (lift_left W l x) (lift_left W l y) z
    mixed x y z := component_transfer U W H hf hs ht (lift_bounded U l x)
      ((H.bounded _).mpr (lift_bounded W l y))
      (lift_left U l x) (hb.at_point W U y) (hf.at_point U W x) (lift_left W l y) z }

theorem mixed_limit {k' : ℕ} {b' : ℝ} {C' : PointedFactor.{u} k' b'} {a' : ℕ → ℝ}
    (U' : ∀ i, Direction (g i) C' (a' i)) {f' : Space k' →ₗ[ℝ] Space k}
    (H : Related g h l) (hf : Converges U W f l) (hf' : Converges U' W f' l)
    (ht : Tendsto a l (𝓝 t))
    (hz : ∀ i x y z, (g i).R ((U i).L x) ((U' i).L y) z = 0)
    (x : Space d) (y : Space k') (z : Space k) :
    (C.atScale t).R (f x) (f' y) z = 0 := by
  have hn := H.null.mp (H.curv _ _ _ (lift_bounded U l x) (lift_bounded U' l y)
    ((H.bounded _).mpr (lift_bounded W l z)))
  apply projected_eq W hn
  · exact (scaled_limit C ht (hf.at_point U W x) (hf'.at_point U' W y)
      (lift_left W l z)).congr' (Eventually.of_forall fun i => ((W i).projection _ _ _).symm)
  · simp only [hz,map_zero]
    exact tendsto_const_nhds

end Rigidity.Jet

end Paper
end AncientKRF
end
