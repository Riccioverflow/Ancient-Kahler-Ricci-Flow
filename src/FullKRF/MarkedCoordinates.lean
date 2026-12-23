import FullKRF.ProjectionTree
import FullKRF.ProductCoordinates

/-! # Global product coordinates for every genuine product marking -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open CompactBlock Whole
variable {m : ℕ}

theorem ProductMarking.coordinates {D : MarkedFactors G J m} (h : ProductMarking J m κ D) :
    ∃ l, Nonempty (D.Coordinates l) := by
  cases h with
  | mk F P nc hs S hd j hj =>
    let Q := P.place nc hs
    have hK := P.complex_coordinates nc hs
    refine ⟨m-P.k,⟨⟨Nat.sub_pos_of_lt P.lt,?_,P.flat,P.flat_smooth,?_,?_,?_,?_,?_,hK.2⟩⟩⟩
    · change (∑ i, (S.factor i).d) + 2*(m-P.k) = n
      rw [S.dim_sum]
      change 2*P.k + 2*(m-P.k) = n
      have hpk := P.lt
      have := P.dim
      omega
    · intro x y hz he
      apply P.e.symm.injective
      exact Prod.ext ((S.same Q x y).mpr he) hz
    · intro a u
      let : Nonempty M := ⟨P.e (Classical.arbitrary (P.block nc hs).X,0)⟩
      obtain ⟨y,hy⟩ := S.select Q a
      let x := P.e (Q.proj y,u)
      have hx : P.e.symm x = (Q.proj y,u) := P.e.symm_apply_apply _
      have hq : Q.proj x = Q.proj y := by
        change (P.e.symm x).1 = Q.proj y
        rw [hx]
      exact ⟨x,congrArg Prod.snd hx,fun i => ((S.same Q x y).mp hq i).trans (hy i)⟩
    · intro E _ _ Y _ _ I f U hz he
      exact P.assemble nc hs (S.smooth_assemble Q he) hz
    · intro x v w
      exact (P.metric_split nc hs x v w).trans
        (congrArg (· + _) (S.metric_sum Q x v w).symm)
    · exact S.complex Q hK.1


end Paper
end AncientKRF
end
