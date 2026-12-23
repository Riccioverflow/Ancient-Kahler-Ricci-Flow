import KRFRank.RankEight
import KRFRank.ConstantPotential

/-! # Revised Theorem 3.3 in every dimension -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}


/-- Theorem 3.3. The classification is on the original manifold, with a single
holomorphic isometry valid on every slice of the ancient flow. -/
theorem AncientFlow.KappaSolution.theorem_3_3 (h : F.KappaSolution J κ) :
    Classification F J := by
  by_contra hf
  obtain ⟨d,a,B,h₈,_,_,_,_,hc,g,f,hs,_,x,y,hxy⟩ :=
    h.shrinker_obstruction hf le_rfl (Classical.arbitrary M)
  let : CompactSpace B.N := hc
  let : NeZero d := ⟨by omega⟩
  exact hxy (hs.constant x y)

/-- In the compact case the global Hermitian symmetries can all be chosen
independently of time. This includes the zero-dimensional factor. -/
theorem AncientFlow.KappaSolution.theorem_3_3_compact [CompactSpace M] (h : F.KappaSolution J κ) :
    CompactHermitianSymmetric F J := by
  by_cases hz : n = 0
  · subst n
    let : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      (Module.finrank_zero_iff (R := ℝ)).mp (by simp)
    refine ⟨inferInstance,inferInstance,h.kahler,fun p =>
      ⟨Diffeomorph.refl (𝓡 0) M ∞,rfl,fun _ => rfl,fun _ => ?_,fun _ _ => ?_,fun t _ => ?_⟩⟩
    · exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    · exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    rw [pullbackMetricCross_refl]
  let : NeZero n := ⟨hz⟩
  exact compact_of_nabla_zero h (h.classification_iff_parallel_past.mp h.theorem_3_3)

/-- Product formulation with the complex dimensions m and k used in the paper.
The compact factor may be a point. The Euclidean factor has dimension m-k. -/
theorem AncientFlow.KappaSolution.theorem_3_3_product (h : F.KappaSolution J κ) :
    SimplyConnectedSpace M ∧ ∃ m k : ℕ, n = 2*m ∧ k ≤ m ∧
      ∃ B : RicciFactor.{u} (2*k) (κ / 4^(m-k)),
        CompactHermitianSymmetric B.flow B.complex ∧ Product.Models B (m-k) F J := by
  obtain ⟨hsc,l,c,B,he,hc,hB,hm⟩ :=
    h.compact_model_of_parallel le_rfl (h.theorem_3_3.parallel le_rfl) (Classical.arbitrary M)
  let : CompactSpace B.N := hB
  have hs := B.solution.theorem_3_3_compact
  obtain ⟨k,hk⟩ := B.even
  refine ⟨hsc,k+l,k,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel_left,← hc,show 2*k = ricciRank (F.S.metric 0) (Classical.arbitrary M) by omega]
  exact ⟨B,hs,hm⟩


end AncientKRF
end
