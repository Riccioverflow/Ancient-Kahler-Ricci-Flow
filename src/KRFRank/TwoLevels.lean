import KRFRank.PeriodicEnds
import KRFRank.GradientSlope

/-! # Two critical levels and the gradient bounds in complex dimension m -/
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


namespace Soliton
open EntropyRigidity

structure TwoLevels (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n,M;ℝ⟯)
    (m d e : ℕ) (r : ℝ) (p q : M) : Prop where
  dim : n = 2*m
  left : 0 < d ∧ d ≤ m
  right : 0 < e ∧ e ≤ m
  sum : m + 1 ≤ d + e
  speed : 0 < r ∧ r < 1/2
  lower : f p = (m : ℝ) - 2*d*r
  upper : f q = (m : ℝ) + 2*e*r
  range : ∀ x, f p ≤ f x ∧ f x ≤ f q
  levels : ∀ x, gradFun g f x = 0 → f x = f p ∨ f x = f q
  rising : ∀ x, gradSq g f x ≤ 2*r*(f x - f p)
  falling : ∀ x, gradSq g f x ≤ 2*r*(f q - f x)

variable [CompactSpace M] [NeZero n] {h : StrictShrinker G J f} {p q : M} {r : ℝ}

theorem FastSlice.two_levels (H : FastSlice h p q r)
    (hA : (action h.kahler f (2*Real.pi/r) : M → M) = id) :
    ∃ m d e : ℕ, TwoLevels G f m d e r p q := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨d',e',hd,he,⟨d,hd'⟩,⟨e,he'⟩,hde,h₁,h₂⟩ :=
    H.bound.periodic_gap h.soliton h.normalized h.positive H.pos hA H.lower H.upper H.gap H.range
  obtain ⟨m,hm⟩ := Sphere.kahler_even h.kahler p
  rw [finrank_euclideanSpace_fin] at hd he hde h₁ h₂
  refine ⟨m,d,e,by omega,⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega,
    ⟨H.pos,H.small⟩,?_,?_,H.range,?_,?_,?_⟩
  · rw [h₁,hm,hd',Nat.cast_add,Nat.cast_add]
    ring
  · rw [h₂,hm,he',Nat.cast_add,Nat.cast_add]
    ring
  · intro x hx
    apply H.levels x _ hx
    have heq : {x : M | id x = x} = univ := Set.eq_univ_of_forall fun _ => rfl
    rw [hA,fixedComponent,heq,connectedComponentIn_univ,PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ x
  · exact H.bound.gradient_slope h.kahler h.positive h.soliton h.normalized (Or.inl rfl)
      (fun z => mul_le_mul_of_nonneg_left (H.range z).1 H.pos.le)
  intro x
  have ha := H.bound.gradient_slope h.kahler h.positive h.soliton h.normalized (Or.inr rfl)
    (p := q) (fun z => mul_le_mul_of_nonpos_left (H.range z).2 (neg_nonpos.mpr H.pos.le)) x
  linarith only [ha]

end Soliton
end AncientKRF
end
