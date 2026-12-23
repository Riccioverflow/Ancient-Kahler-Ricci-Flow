import KRFRank.LocalBlockParallel
import KRFRank.LocalMembers
import KRFRank.BlockAlternative
import KRFRank.ParallelCriterion

/-! # A parallel splitting or positive bisectional curvature on noncompact positive Ricci factors -/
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

/-- Parallel complementary distributions, with both ranks strictly positive. -/
def TwoPlanes.HasParallelSplit (g : SmoothRiemannianMetric (𝓡 n) M) : Prop :=
  ∃ (D : TangentReflection g) (k l : ℕ),
    D.Parallel ∧ 0 < k ∧ 0 < l ∧ D.HasRank 1 k ∧ D.HasRank (-1) l

section
variable [NeZero n] [ConnectedSpace M] [SimplyConnectedSpace M]


variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {κ t : ℝ}

theorem TwoPlanes.irreducible_of_no_split (hn : ¬ HasParallelSplit (F.S.metric t))
    (h : F.KappaSolution J κ) (ht : t < 0)
    (hr : ∀ (x : M) (v : TangentSpace I₁ x), v ≠ 0 → 0 < ricciTensor (F.S.metric t) x v v) (x : M) :
    Holonomy.Irreducible (pairAlgebra (F.S.metric t) J x) := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : T2Space (TangentBundle I₁ M) := inferInstance
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace En M
  let g := F.S.metric t
  have hk := h.kahler t ht.le
  have hc : CommutingBlocks g J := fun y _ _ hp hq =>
    NullBlock.commute h.kahler h.bk ht (hr y) hp hq
  have hh := local_nullPairs h.kahler h.bk ht
  intro W hi
  obtain ⟨P,hp,he⟩ := nullBlock_of_invariant hk (curvature_member_local h.kahler h.bk ht x) hi
  obtain ⟨L,hl,hlx⟩ := hh.block_field hk hc hp
  have hs (y : M) (u v : TangentSpace I₁ y) :
      hl.tensor y (vec2 u v) = hl.tensor y (vec2 v u) := by
    rw [hl.value,hl.value,(hl.block y).symm,g.symm]
  obtain ⟨d,hd⟩ := (parallel_alternative hk (F.complete t ht.le) hs
    (hl.local_projection_parallel hh hk hc)).resolve_right hn
  have hv (a b : TangentSpace I₁ x) : g.inner x (P a) b = d * g.inner x a b := by
    rw [← hlx,← hl.value,hd,Tensor0SSpace.smul_apply,smul_eq_mul,metricTensor0S_apply]
    rfl
  by_cases h₁ : d = 1
  · right
    apply top_unique
    intro a _
    apply (he a).mp
    apply inner_ext g
    intro b
    rw [g.symm,hv,h₁,one_mul,g.symm]
  left
  apply bot_unique
  intro a ha
  change a = 0
  by_contra hu
  have ha' := hv a a
  rw [(he a).mpr ha] at ha'
  apply h₁
  exact mul_right_cancel₀ (g.pos x _ hu).ne' (ha'.symm.trans (one_mul _).symm)

theorem TwoPlanes.parallel_or_positive_of_no_split (hn : ¬ HasParallelSplit (F.S.metric t))
    (h : F.KappaSolution J κ) (ht : t < 0)
    (hr : ∀ (x : M) (v : TangentSpace I₁ x), v ≠ 0 → 0 < ricciTensor (F.S.metric t) x v v) :
    Symmetry.ParallelCurvature (F.S.metric t) ∨ StrictBK (F.S.metric t) J := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : T2Space (TangentBundle I₁ M) := inferInstance
  by_cases hp : StrictBK (F.S.metric t) J
  · exact Or.inr hp
  left
  intro x
  obtain ⟨u,v,hu,hv,hnul⟩ := (local_nullPairs h.kahler h.bk ht).null_everywhere
    (h.kahler t ht.le) (h.bk t ht.le) hp x
  have he := parallel_at_of_irreducible_local h.kahler h.bk ht (hr x)
    (TwoPlanes.irreducible_of_no_split hn h ht hr x) hu hv hnul
  ext z
  have hz : z = vec5 (I := I₁) (z 0) (z 1) (z 2) (z 3) (z 4) := by
    funext i; fin_cases i <;> rfl
  change metricNabla0S (F.S.metric t) (metricRm04 (F.S.metric t)) x z = 0
  rw [hz,← dRm_eq_vec]
  exact he _ _ _ _ _
end

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

theorem Product.RicciFactor.split_or_positive {n : ℕ} {κ t : ℝ} (B : RicciFactor.{u} n κ)
    (hd : 2 ≤ n) (hn : ¬ CompactSpace B.N) (ht : t < 0) :
    HasParallelSplit (B.flow.S.metric t) ∨ StrictBK (B.flow.S.metric t) B.complex := by
  let : NeZero n := ⟨by omega⟩
  refine or_iff_not_imp_left.mpr fun hs => ?_
  exact (TwoPlanes.parallel_or_positive_of_no_split hs B.solution ht (B.positive t ht.le)).resolve_left
    fun hp => hn (B.compact_of_parallel hd ht.le hp)

end AncientKRF
end
