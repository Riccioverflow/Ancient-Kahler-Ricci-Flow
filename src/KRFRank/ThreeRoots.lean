import KRFRank.CoverLevels

/-! # Root count and weighted sum for three critical values -/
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
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {x : M} {z : ℕ} {h : StrictShrinker G J f}

theorem FastSlice.three_roots (H : FastSlice h p q r) (hm : n = 2*m)
    (hl : ∀ y, gradFun G f y = 0 → f y = f p ∨ f y = f x ∨ f y = f q)
    (hp : Module.finrank ℝ (weightSpace G p 0) = 2*d)
    (hq : Module.finrank ℝ (weightSpace G q 0) = 2*e)
    (hc : ∀ y ∈ criticalLevel G f (f x), Module.finrank ℝ (weightSpace G y 0) ≤ 2*z)
    (ht : d+e+z+2 ≤ m) :
    d+e+z+2 = m ∧
    ((m:ℝ)+1)*m < (d+1:ℝ)*f p + (z+1:ℝ)*f x + (e+1:ℝ)*f q := by
  let A := List.replicate (d+1) (f p)
  let B := List.replicate (z+1) (f x)
  let C := List.replicate (e+1) (f q)
  let L := A ++ B ++ C
  have hL : CoversLevels G f m L := by
    intro y hy
    rcases hl y hy with h₁|h₁|h₁
    · rw [h₁]
      refine ⟨d,by omega,fun u hu => ?_,?_⟩
      · rw [H.extreme_rank (x := p) (.inl fun v => (H.range v).1) hu.2,hp]
      simpa only [List.nil_append,List.append_assoc,A,L] using
        rootsProduct_root [] (B ++ C) (f p) (d+1)
    · rw [h₁]
      exact ⟨z,by omega,hc,rootsProduct_root A C (f x) (z+1)⟩
    rw [h₁]
    refine ⟨e,by omega,fun u hu => ?_,?_⟩
    · rw [H.extreme_rank (x := q) (.inr fun v => (H.range v).2) hu.2,hq]
    simpa only [List.append_nil,L,C] using rootsProduct_root (A ++ B) [] (f q) (e+1)
  have hlen : L.length = d+1+(z+1)+(e+1) := by
    simp only [L,A,B,C,List.length_append,List.length_replicate]
  have hcnt := H.roots_count hm hL
  have hs := H.roots_sum hm hL (by omega)
  refine ⟨by omega,?_⟩
  simpa only [L,A,B,C,List.sum_append,List.sum_replicate,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] using hs


end Soliton
end AncientKRF
end
