import KRFRank.SurfaceFactors
import KRFRank.RoundLine
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # The scalar curvature of the product of two compact surface κ-solutions -/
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
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}



open TwoPlanes Factor Rectangles
local notation "I₄" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

attribute [local instance] CompactSurface.topology CompactSurface.charted CompactSurface.smooth
  CompactSurface.t2 CompactSurface.sigma CompactSurface.connected CompactSurface.compact

open Backward Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
variable {A B : CompactSurface.{u}}

open DifferentialGeometry.Geometry.Operator

omit [ConnectedSpace M] in
theorem symmetric_scalar_constant (hs : CompactHermitianSymmetric F J)
    (t : ℝ) (ht : t ≤ 0) (x y : M) :
    metricScalarAt (F.S.metric t) x = metricScalarAt (F.S.metric t) y := by
  let : ConnectedSpace M := hs.2.1
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let g := F.S.metric t
  let f := metricScalarAt g
  have hd : MDifferentiable (𝓡 n) 𝓘(ℝ,ℝ) f := (metricScalar_smooth g).mdifferentiable (by simp)
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := f)
    (isLocallyConstant_of_mfderiv_eq_zero hd ?_) x y
  intro p
  obtain ⟨s,hp,_,hn,_,hi⟩ := hs.2.2.2 p
  have he : f ∘ s = f := by
    funext z
    exact (metricScalar_cross g s z).symm.trans (congrArg (fun G => metricScalarAt G z) (hi t ht))
  apply ContinuousLinearMap.ext
  intro v
  have hh := congrArg (fun u => (mfderiv (𝓡 n) 𝓘(ℝ,ℝ) u p v : ℝ)) he
  rw [mfderiv_comp_apply p (hd _) (s.contMDiff.mdifferentiable (by simp) _)] at hh
  let L (q : M) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mfderiv (𝓡 n) 𝓘(ℝ,ℝ) f q
  change L (s p) (mfderiv (𝓡 n) (𝓡 n) s p v) = L p v at hh
  rw [hn,hp,map_neg] at hh
  change L p v = 0
  linarith only [hh]

theorem CompactSurface.round (h : A.flow.KappaSolution A.complex κ) :
    CompactHermitianSymmetric A.flow A.complex ∧ Surface.ShrinkingRound A.flow := by
  let : SimplyConnectedSpace A.N := h.simply_of_compact
  let C : RicciFactor.{u} 2 κ :=
    { N := A.N, flow := A.flow, complex := A.complex,
      solution := h, positive := h.compact_ricci_positive }
  exact ⟨(C.surface rfl).1,C.round_two⟩

omit [ConnectedSpace M] in
theorem SurfaceFactors.zero_gradient (h : SurfaceFactors F J A B)
    (ha : CompactHermitianSymmetric A.flow A.complex)
    (hb : CompactHermitianSymmetric B.flow B.complex)
    (t : ℝ) (ht : t ≤ 0) (x : M) : gradientFun (F.S.metric t) (F.S.scalar t) x = 0 := by
  obtain ⟨e,_,he⟩ := h
  let a := Classical.arbitrary A.N
  let b := Classical.arbitrary B.N
  have hs : F.S.scalar t = fun _ => metricScalarAt (A.flow.S.metric t) a +
      metricScalarAt (B.flow.S.metric t) b := by
    funext z
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective z
    change metricScalarAt (F.S.metric t) (e (p,q)) = _
    rw [← metricScalar_cross _ e,he t ht,metricScalarAt_productMetric]
    exact congrArg₂ (· + ·) (symmetric_scalar_constant ha t ht p a)
      (symmetric_scalar_constant hb t ht q b)
  rw [hs,gradientFun_const]

end AncientKRF
end
