import FullKRF.LeafTransition
import FullKRF.TransitionBall

/-! # Every large leaf through a point of the inner overlap lies in the domain of the second chart -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}

namespace Pair
variable (p : Pair.{u} n m κ ε) {a : ℝ} {i : Fin p.P.P.count}

def interior : Interior.{u} n m κ ε where
  M := p.M
  G := p.G
  J := p.J
  x := p.x
  P := p.P
  marked := p.left
  z := ⟨p.z,p.overlap.1.choose⟩
  y := p.y
  Q := p.Q
  right := p.right
  mem := p.overlap.2.choose

theorem in_domain (hs : Small n m ε) (ha : 0 < a)
    (hi : a ≤ p.P.P.s i) (hb : leafDiameter m a < ε⁻¹/16)
    (S : p.P.Leaf i) (hz : S.base.val = p.z) (u : (p.P.P.B i).X) :
    S.map u ∈ p.Q.D.C.U := by
  have h₁ : p.P.image p.z = (p.P.D.C.φ S.base).val := by
    rw [← hz]
    exact p.P.D.C.ambient_apply _
  have h₂ : p.P.image (S.map u) = (p.P.P.B i).leaf (p.P.image p.z) u :=
    (p.P.D.C.ambient_apply ⟨S.map u,S.in_chart u⟩).trans
      ((S.image u).trans (by rw [h₁]))
  have hm : p.P.image (S.map u) ∈ riemannianBallOf p.P.D.H (p.P.image p.z) (ε⁻¹/16) := by
    rw [h₂]
    apply ((p.P.P.B i).leaf_dist _ _).trans_lt
    apply ((p.P.P.einstein i).small ha hi _ _).trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (leafDiameter_nonneg _ _)).mpr hb
  have hx := (p.P.transition_domain p.Q hs p.overlap).1 hm
  have hback : p.P.D.C.ambient.symm (p.P.image (S.map u)) ∈ p.Q.D.C.U := hx.2
  have he : p.P.D.C.ambient.symm (p.P.image (S.map u)) = S.map u :=
    p.P.D.C.ambient.left_inv (show S.map u ∈ p.P.D.C.ambient.source from S.in_chart u)
  exact (congrArg (fun x => x ∈ p.Q.D.C.U) he).mp hback

def sheet (hs : Small n m ε) (ha : 0 < a)
    (hi : a ≤ p.P.P.s i) (hb : leafDiameter m a < ε⁻¹/16)
    (ht : ε ≤ tubeThreshold m a) : p.interior.Sheet i :=
  let S := MarkedChart.Leaf.through p.P i ha ht hi (p.P.W_subset_V p.overlap.1)
  ⟨S,rfl,p.in_domain hs ha hi hb S rfl⟩

end Pair
end Overlap

end Paper
end AncientKRF
end
