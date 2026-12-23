import KRFRank.ExchangeNull
import KRFRank.ExchangeDetermined
import KRFRank.CompleteMetricProduct
import KRFRank.LocalSphere

/-! # One exchange for the entire ancient flow from splittings arbitrarily far in the past -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]
  {J : TangentJ (𝓡 n) M}

open TwoPlanes Rectangles Factor
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}

namespace Rectangles
variable {m : M → M → M}

def Realized (g : SmoothRiemannianMetric (𝓡 n) M) (m : M → M → M) : Prop :=
  ∃ (D : TangentReflection g) (k l : ℕ),
    0 < k ∧ 0 < l ∧ D.HasRank 1 k ∧ D.HasRank (-1) l ∧ D.MetricProduct 1 m

theorem Realized.law (h : Realized g m) : RectangleLaw m := by
  obtain ⟨_,_,_,_,_,_,_,hm⟩ := h
  exact hm.law

theorem Realized.iso (h : Realized g m) : Rigid (g.prod g) (exchange m) := by
  obtain ⟨_,_,_,_,_,_,_,hm⟩ := h
  exact hm.iso

theorem Realized.null [ConnectedSpace M] (h : Realized g m) {G : SmoothRiemannianMetric (𝓡 n) M}
    (hi : Rigid (G.prod G) (exchange m))
    (hk : IsKahler g J) (hr : ∀ x v, v ≠ 0 → 0 < ricciTensor g x v v) (p : M) :
    NullBlock G J (x := p) (coordEnd m p) := by
  obtain ⟨D,k,l,_,_,ha,hb,hm⟩ := h
  obtain ⟨a,b,h₁,h₂,e,he⟩ := hm.diffeomorphism ha hb p
  let : ConnectedSpace (Leaf m p) := hm.law.connected hm.smooth.continuous p
  let : ConnectedSpace (Leaf (Function.swap m) p) := hm.swap.law.connected hm.swap.smooth.continuous p
  let x : Leaf m p := ⟨p,hm.law.diag _⟩
  let y : Leaf (Function.swap m) p := ⟨p,hm.law.diag _⟩
  obtain ⟨A,B,hj⟩ := holomorphic_of_positive e (hm.fixed_blocks he x y) hk hr
  exact coordEnd_null hi he hj p

def Fixed [SigmaCompactSpace M] (F : AncientFlow (𝓡 n) M) (m : M → M → M) : Prop :=
  (∃ t ≤ (0:ℝ), Realized (F.S.metric t) m) ∧
    ∀ t ≤ 0, Rigid ((F.S.metric t).prod (F.S.metric t)) (exchange m)
end Rectangles

variable [SigmaCompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M] [NeZero n]
    {F : AncientFlow (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.fixed_exchange (h : F.KappaSolution J κ)
    (hr : ∀ t ≤ 0, ∀ x v, v ≠ 0 → 0 < ricciTensor (F.S.metric t) x v v)
    (hs : ∀ t < 0, ∃ s ≤ t, HasParallelSplit (F.S.metric s)) :
    ∃ m, Rectangles.Fixed F m := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have ha (i : ℕ) : ∃ (s : ℝ) (m : M → M → M), s ≤ -(i:ℝ)-1 ∧ Realized (F.S.metric s) m := by
    obtain ⟨s,ht,D,k,l,hd,hk,hl,h₁,h₂⟩ := hs (-(i:ℝ)-1) (by linarith [(Nat.cast_nonneg (α := ℝ) i)])
    obtain ⟨m,hm⟩ := h.metric_product_of_parallel (show s ≤ 0 by linarith [(Nat.cast_nonneg (α := ℝ) i)]) hd
    exact ⟨s,m,ht,D,k,l,hk,hl,h₁,h₂,hm⟩
  choose a m hb hm using ha
  have ht (i : ℕ) : a i ≤ -1 := by linarith [hb i,Nat.cast_nonneg (α := ℝ) i]
  have h₀ : (-1:ℝ) < 0 := by norm_num
  have hi (i) := (hm i).law.later h (ht i) h₀.le (hm i).iso
  let p := Classical.arbitrary M
  let Q (i : ℕ) : TangentSpace I₁ p →L[ℝ] TangentSpace I₁ p := coordEnd (n := n) (m i) p
  have hp (i : ℕ) : NullBlock (F.S.metric (-1)) J (x := p) (Q i) :=
    (hm i).null (hi i) (h.kahler _ ((ht i).trans h₀.le)) (hr _ ((ht i).trans h₀.le)) p
  obtain ⟨i,hh⟩ := NullBlock.repeat Q hp (fun i j =>
    NullBlock.commute h.kahler h.bk h₀ (hr _ h₀.le p) (hp i) (hp j))
  refine ⟨m i,⟨a i,(ht i).trans h₀.le,hm i⟩,fun t h₁ => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (-t)
  obtain ⟨j,hj,hq⟩ := hh k
  have he : m j = m i := (hm j).law.eq_of_coordEnd (hm i).law (hi j) (hi i) (p := p) hq
  rw [← he]
  exact (hm j).law.later h (show a j ≤ t by linarith [hb j,show (k:ℝ) ≤ j by exact_mod_cast hj]) h₁ (hm j).iso

end AncientKRF
end
