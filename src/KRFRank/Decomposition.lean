import KRFRank.GlobalAlternative
import KRFRank.KappaFactors
import KRFRank.ProductTopology

/-! # Both leaves of a fixed exchange carry positive Ricci κ-solutions -/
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

namespace Product.RicciFactor

variable (C : RicciFactor.{u} n κ)

/-- Two positive-dimensional, simply connected positive Ricci κ-solutions,
with one fixed holomorphic isometry for every time in the closed past. -/
def Decomposes : Prop :=
  ∃ (k l : ℕ) (a b : ℝ) (L : RicciFactor.{u} k a) (R : RicciFactor.{u} l b),
    0 < k ∧ 0 < l ∧ k+l = n ∧
    ∃ e : (L.N × R.N) ≃ₘ⟮(𝓡 k).prod (𝓡 l),𝓡 n⟯ C.N,
      Preserves e C.complex L.complex R.complex ∧
      ∀ t ≤ 0, pullbackMetricCross (C.flow.S.metric t) e =
        (L.flow.S.metric t).prod (R.flow.S.metric t)

open Rectangles

theorem decomposes_of_fixed {m : C.N → C.N → C.N} (h : Fixed C.flow m) :
    C.Decomposes := by
  obtain ⟨⟨s,hs,D,k,l,hk,hl,ha,hb,hm⟩,hi⟩ := h
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero l := ⟨hl.ne'⟩
  let p := Classical.arbitrary C.N
  obtain ⟨a,b,h₁,h₂,e,he⟩ := hm.diffeomorphism ha hb p
  let : ConnectedSpace (Leaf m p) := hm.law.connected hm.smooth.continuous p
  let : ConnectedSpace (Leaf (Function.swap m) p) := hm.swap.law.connected hm.swap.smooth.continuous p
  let x : Leaf m p := ⟨p,hm.law.diag _⟩
  let y : Leaf (Function.swap m) p := ⟨p,hm.law.diag _⟩
  obtain ⟨⟨ht₁,hc₁⟩,⟨ht₂,hc₂⟩⟩ := product_topology e.toHomeomorph x y
  have hd : k + l = n := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      (e.mfderivToContinuousLinearEquiv (by simp) (x,y)).toLinearEquiv.finrank_eq
    simpa only [Module.finrank_prod,finrank_euclideanSpace_fin] using hdim
  obtain ⟨A,B,hj⟩ := holomorphic_of_positive e (hm.fixed_blocks he x y)
    (C.solution.kahler s hs) (C.positive s hs)
  obtain ⟨L,R,c,d,hL,hR,hr⟩ := kappa_of_fixed_product C.solution e hj
    (g' := fun t => sliceLeft (pullbackMetricCross (C.flow.S.metric t) e) y)
    (k' := fun t => sliceRight (pullbackMetricCross (C.flow.S.metric t) e) x)
    (fun t ht => blocks_of_exchange (hi t ht) he x y)
  have hp (t : ℝ) (ht : t ≤ 0) := positive_of_product e (hr t ht) (C.positive t ht)
  let P : RicciFactor.{u} k c :=
    ⟨Leaf m p,L,A,hL,fun t ht => (hp t ht).1⟩
  let Q : RicciFactor.{u} l d :=
    ⟨Leaf (Function.swap m) p,R,B,hR,fun t ht => (hp t ht).2⟩
  exact ⟨k,l,c,d,P,Q,hk,hl,hd,e,hj,hr⟩

end Product.RicciFactor

end AncientKRF
end
