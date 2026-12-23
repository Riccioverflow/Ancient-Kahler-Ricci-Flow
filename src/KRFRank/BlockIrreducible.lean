import KRFRank.BlockParallel
import KRFRank.IndecomposableEinstein

/-! # Indecomposability implies irreducibility of the algebra determined by zero bisections -/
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

theorem NoCompactSplit.irreducible (hn : NoCompactSplit (F.S.metric t))
    (h : F.KappaSolution J κ) (ht : t < 0) (x : M) :
    Holonomy.Irreducible (pairAlgebra (F.S.metric t) J x) := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : T2Space (TangentBundle I₁ M) := inferInstance
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace En M
  let g := F.S.metric t
  have hk := h.kahler t ht.le
  have hc : CommutingBlocks g J := fun y _ _ hp hq =>
    NullBlock.commute h.kahler h.bk ht (h.compact_ricci_positive t ht.le y) hp hq
  have hh := horizontal_nullPairs h.kahler h.bk ht
  intro W hi
  obtain ⟨P,hp,he⟩ := nullBlock_of_invariant hk (curvature_member h.kahler h.bk ht x) hi
  obtain ⟨L,hl,hlx⟩ := hh.block_field hk hc hp
  have hs (y : M) (u v : TangentSpace I₁ y) :
      hl.tensor y (vec2 u v) = hl.tensor y (vec2 v u) := by
    rw [hl.value,hl.value,(hl.block y).symm,g.symm]
  obtain ⟨d,hd⟩ := hn.scalar_form hk hs (hl.projection_parallel hh hk hc)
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

end AncientKRF
end
