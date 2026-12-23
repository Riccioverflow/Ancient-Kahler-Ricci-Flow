import FullKRF.ProjectedMetric

/-! # A large component is unique as soon as one projected component is almost isometric -/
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

namespace Interior
variable {p : Interior.{u} n m κ ε} {i : Fin p.P.P.count}
    {j k : Fin p.Q.P.count} {δ : ℝ}

def Large (p : Interior.{u} n m κ ε) (i : Fin p.P.P.count) (j : Fin p.Q.P.count) : Prop :=
  ∃ v, p.src.metric i v v / 2 < p.part i j v

theorem Strong.large (hs : p.Strong i j δ) (hd : δ ≤ 1/8) :
    p.Large i j := by
  have hn := (p.P.P.einstein i).lower
  let : NeZero (p.P.P.B i).d := ⟨by omega⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : Space (p.P.P.B i).d)
  have hp : 0 < p.src.metric i v v := (p.P.P.B i).g.pos _ _ hv
  exact ⟨v,by linarith only [hp,hs.lower v,mul_le_mul_of_nonneg_right hd hp.le]⟩

theorem part_eq (v : Space (p.P.P.B i).d) (j : Fin p.Q.P.count) :
    p.part i j v = p.Q.P.part j p.tgt.model.p (p.along i v) (p.along i v) := by
  rw [MarkedFactors.part,p.Q.P.deriv_proj]
  rfl

theorem part_add (hne : j ≠ k) (v : Space (p.P.P.B i).d) :
    p.part i j v + p.part i k v ≤ p.total i v := by
  let w := p.along i v
  have hn (l : Fin p.Q.P.count) (_ : l ∈ Finset.univ) :
      0 ≤ p.Q.P.part l p.tgt.model.p w w := metric_inner_self_nonneg _ _ _
  have hb := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({j,k} : Finset (Fin p.Q.P.count))) (fun l hl _ => hn l hl)).trans
    (p.right.part_bound p.tgt.model.p w)
  rw [Finset.sum_pair hne] at hb
  rw [part_eq v j,part_eq v k]
  exact hb

theorem Large.eq (h : p.Large i j) (hs : p.Strong i k δ) (hd : δ ≤ 1/8) : j = k := by
  obtain ⟨v,hv⟩ := h
  have hn : 0 ≤ p.src.metric i v v :=
    metric_inner_self_nonneg (p.P.P.B i).g (p.P.P.proj i p.src.model.p) v
  by_contra he
  linarith only [hv,part_add he (p := p) v,hs.lower v,hs.upper v,
    mul_le_mul_of_nonneg_right hd hn,hn]

end Interior
end Overlap

end Paper
end AncientKRF
end
