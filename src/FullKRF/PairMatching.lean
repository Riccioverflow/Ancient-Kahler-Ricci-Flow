import FullKRF.SheetNormal
import FullKRF.SheetOrientation
import FullKRF.SheetConnected
import FullKRF.WholeSheet

/-! # Whole-leaf orientation-preserving matches with the prescribed distance tolerance -/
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

open FormPower

namespace Interior.Sheet
variable {p : Interior.{u} n m κ ε} {i : Fin p.P.P.count} {j : Fin p.Q.P.count}
    {δ a r : ℝ} (D : Sheet p i)

theorem near (T : p.Q.Leaf j) (ht : T.base = p.tgt.z)
    (ha : 0 < a) (hi : a ≤ p.P.P.s i) (hδ : 0 < δ) (hd : δ ≤ 1/8)
    (hc : cost m * δ < 1) (hb : Real.sqrt (2*δ)*leafDiameter m a < r)
    (hm : p.P.HolomorphicMatch p.Q i j r)
    (hg : ∀ p : Interior.{u} n m κ ε, p.Good a r δ) (hs : p.Strong i j δ) :
    Nonempty (MarkedChart.NearMatch D.S T r) := by
  have he : p.P.SameMetric p.Q i j := by
    obtain ⟨_,g,he,_⟩ := hm
    exact ⟨g,he⟩
  have h := D.propagate hg hi hd hs
  obtain ⟨f,hf⟩ := D.diffeo hd he h
  refine ⟨⟨he,f,D.oriented hδ hd hc h hf,D.domain,?_⟩⟩
  intro u
  rw [hf,ht]
  have hu := D.close ha hi hδ hb h u
  rw [D.at_target] at hu
  exact hu

end Interior.Sheet

namespace Pair
variable {a r δ : ℝ} (p : Pair.{u} n m κ ε)

theorem matching (hs : Small n m ε) (ha : 0 < a)
    (hb : leafDiameter m a < ε⁻¹/16)
    (ht : ε ≤ tubeThreshold m a) (ht' : ε ≤ tubeThreshold m (a/2))
    (hδ : 0 < δ) (hd : δ ≤ 1/8) (hc : cost m * δ < 1)
    (hdist : Real.sqrt (2*δ)*leafDiameter m a < r)
    (hg : ∀ z : Interior.{u} n m κ ε, z.Good a r δ) :
    p.Matched a r := by
  obtain ⟨f,hf,h⟩ := hg p.interior
  refine ⟨f,hf,?_⟩
  intro i
  obtain ⟨hq,hm,hj⟩ := h i
  let D := p.sheet hs ha i.property hb ht
  let T := MarkedChart.Leaf.through p.Q (f i) (half_pos ha) ht' hq
    (p.Q.W_subset_V p.overlap.2)
  exact ⟨hq,hm,D.S,T,congrArg Subtype.val D.base,rfl,
    D.near T rfl ha i.property hδ hd hc hdist hm hg hj⟩

end Pair
end Overlap

end Paper
end AncientKRF
end
