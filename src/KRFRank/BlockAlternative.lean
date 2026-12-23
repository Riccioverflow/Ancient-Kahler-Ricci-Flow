import KRFRank.BlockIrreducible
import KRFRank.BlockIsometry

/-! # The positive bisection alternative on an indecomposable compact factor -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
namespace AncientKRF
open EntropyRigidity

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]
  {J : TangentJ (𝓡 n) M}

open TwoPlanes
open Filter
open scoped Topology


local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}


open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open TensorNabla TensorNabla.Regularity
local notation "Rk" => Module.finrank ℝ En
local notation "Fn" => C^∞⟮I₁,M;ℝ⟯


variable [NeZero n] [ConnectedSpace M] [CompactSpace M] [SimplyConnectedSpace M]


variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {κ t : ℝ}

theorem NoCompactSplit.parallel_or_positive (hn : NoCompactSplit (F.S.metric t))
    (h : F.KappaSolution J κ) (ht : t < 0) :
    Symmetry.ParallelCurvature (F.S.metric t) ∨ StrictBK (F.S.metric t) J := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : T2Space (TangentBundle I₁ M) := inferInstance
  by_cases hp : StrictBK (F.S.metric t) J
  · exact Or.inr hp
  left
  intro x
  obtain ⟨u,v,hu,hv,hnul⟩ := (horizontal_nullPairs h.kahler h.bk ht).null_everywhere
    (h.kahler t ht.le) (h.bk t ht.le) hp x
  have he := parallel_at_of_irreducible h.kahler h.bk ht (h.compact_ricci_positive t ht.le x)
    (hn.irreducible h ht x) hu hv hnul
  ext z
  have hz : z = vec5 (I := I₁) (z 0) (z 1) (z 2) (z 3) (z 4) := by
    funext i; fin_cases i <;> rfl
  change metricNabla0S (F.S.metric t) (metricRm04 (F.S.metric t)) x z = 0
  rw [hz,← dRm_eq_vec]
  exact he _ _ _ _ _

end AncientKRF
end
