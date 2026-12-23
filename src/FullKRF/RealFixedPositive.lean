import FullKRF.RealExchangeBlock
import FullKRF.RealExchangeLater
import FullKRF.RealMetricProduct
import FullKRF.PicBlockCommute

/-! # A fixed exchange from positive Ricci at one time and splittings arbitrarily far back -/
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

open TwoPlanes Rectangles Isotropic.Deform.Jacobi
local notation "Iₙ" => 𝓡 n
variable [SimplyConnectedSpace M] [NeZero n]

theorem RealKappa.fixed_exchange_of_positive (h : RealKappa F κ) (ht : t < 0)
    (hr : ∀ y, ∀ v : TangentSpace Iₙ y, v ≠ 0 → 0 < ricciTensor (F.S.metric t) y v v)
    (hs : ∀ r < (0:ℝ), ∃ a ≤ r, HasParallelSplit (F.S.metric a)) :
    ∃ m, Rectangles.Fixed F m := by
  have ha (i : ℕ) : ∃ (a : ℝ) (m : M → M → M), a ≤ t - (i:ℝ) ∧ Realized (F.S.metric a) m := by
    have ht' : t - (i:ℝ) < 0 := sub_neg.mpr (ht.trans_le (Nat.cast_nonneg i))
    obtain ⟨a,hle,D,k,l,hd,hk,hl,h₁,h₂⟩ := hs _ ht'
    obtain ⟨m,hm⟩ := h.metric_product_of_parallel (hle.trans ht'.le) hd
    exact ⟨a,m,hle,D,k,l,hk,hl,h₁,h₂,hm⟩
  choose a m hb hm using ha
  have hl (i : ℕ) : a i ≤ t := (hb i).trans (sub_le_self _ (Nat.cast_nonneg _))
  have hi (i) := (hm i).law.uniform_later h.bounded (hl i) ht.le (hm i).iso
  let p := Classical.arbitrary M
  let Q (i : ℕ) : TangentSpace Iₙ p →L[ℝ] TangentSpace Iₙ p := coordEnd (n := n) (m i) p
  have hp (i : ℕ) : Block (F.S.metric t) (x := p) (Q i) := (hm i).block (hi i) p
  have hQ (i : ℕ) : NullBlock (F.S.metric t) 0 (x := p) (Q i) := by
    refine ⟨(hp i).symm,(hp i).idem,fun u v => ?_⟩
    simp only [bisec,Pi.zero_apply,LinearMap.zero_apply]
    exact Isotropic.zero₂ (Eternal.algebraic _ _) _ _ _
  have hc := commuting_of_positive (flow_algebra h.pic ht) hr
  obtain ⟨i,hh⟩ := NullBlock.repeat Q hQ (fun i j => hc p _ _ (hp i) (hp j))
  refine ⟨m i,⟨a i,(hl i).trans ht.le,hm i⟩,fun s h₁ => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (t-s)
  obtain ⟨j,hj,hq⟩ := hh k
  have he : m j = m i := (hm j).law.eq_of_coordEnd (hm i).law (hi j) (hi i) (p := p) hq
  rw [← he]
  exact (hm j).law.uniform_later h.bounded
    (show a j ≤ s by linarith [hb j,show (k:ℝ) ≤ j by exact_mod_cast hj]) h₁ (hm j).iso

end Paper
end AncientKRF
end
