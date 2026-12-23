import FullKRF.ProjectionLimit

/-! # Nonflat source curvature cannot vanish in every target direction -/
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


variable [l.NeBot]

theorem no_loss (H : Related g h l) (hs : Tendsto r l (𝓝 s)) (hn : s ≠ 0)
    (hf : ∀ x y z : Space d, Null h l (fun i => (h i).R ((U i).L x) ((U i).L y) ((U i).L z))) :
    False := by
  have he : (A.atScale s).R = 0 := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
    have h₁ := H.null.mpr (hf x y z)
    have h₂ := (H.curv _ _ _ (lift_bounded U l x) (lift_bounded U l y) (lift_bounded U l z)).neg
    have h₃ : Null g l (fun i =>
        (g i).R ((U i).L x) ((U i).L y) ((U i).L z) - 0) := by
      simpa only [sub_zero,neg_sub,sub_add_cancel] using h₂.add h₁
    change s • A.curv x y z = 0
    apply projected_eq U h₃
    · exact (scaled_limit A hs (lift_left U l x) (lift_left U l y)
        (lift_left U l z)).congr' (Eventually.of_forall fun i => ((U i).projection _ _ _).symm)
    · simp only [map_zero]
      exact tendsto_const_nhds
  exact (A.atScale s).nonzero (by rwa [atScale_scalar]) ((A.atScale s).flat.mp he)

omit [l.NeBot] in
theorem projection_null (hf : Converges U W 0 l) (ht : Tendsto a l (𝓝 t)) (x y z : Space d) :
    Tendsto (fun i => (W i).P ((h i).R ((U i).L x) ((U i).L y) ((U i).L z))) l (𝓝 0) := by
  have he := scaled_limit C ht (hf.at_point U W x) (hf.at_point U W y) (hf.at_point U W z)
  simp only [LinearMap.zero_apply,map_zero,smul_zero] at he
  exact he.congr' (Eventually.of_forall fun i => ((W i).projection _ _ _).symm)

end Rigidity.Jet

end Paper
end AncientKRF
end
