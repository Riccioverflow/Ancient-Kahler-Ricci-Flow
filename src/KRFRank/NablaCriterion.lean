import KRFRank.ParallelSymmetry
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureDerivative

/-! # Odd derivatives at reflection centers and the compact symmetry criterion -/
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
open Filter
open scoped Topology
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


namespace Symmetry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable [NeZero n] [CompactSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

omit [NeZero n] [CompactSpace M] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem Reflection.odd_derivative {p : M} {s : M ≃ₘ⟮I₁,I₁⟯ M} (hs : Reflection g p s)
    {k : ℕ} (hk : Odd k) : curvCovDeriv g k p = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have he := curvCovDeriv_pullbackMetric g s k p v
  rw [hs.iso] at he
  let T (x : M) (w : Fin (k+4) → En) : ℝ := curvCovDeriv g k x w
  change T p v = T (s p) (fun i => mfderiv I₁ I₁ s p (v i)) at he
  simp only [hs.fixed,hs.neg] at he
  have hodd : Odd (k+4) := hk.add_even (by decide)
  have hu : T p (fun i => -v i) = -T p v := by
    simpa [T,hodd.neg_one_pow] using
      (curvCovDeriv g k p).toMultilinearMap.map_smul_univ (fun _ => (-1:ℝ)) v
  change T p v = 0
  linarith only [he,hu]

omit [NeZero n] [CompactSpace M] [ConnectedSpace M] in
theorem nabla_zero (hs : CompactHermitianSymmetric F J) (t : ℝ) (ht : t ≤ 0) :
    ParallelCurvature (F.S.metric t) := by
  intro p
  obtain ⟨s,hp,_,hd,_,hg⟩ := hs.2.2.2 p
  have hr : Reflection (F.S.metric t) p s := ⟨hp,hd,hg t ht⟩
  exact hr.odd_derivative (k := 1) (by decide)

theorem compact_iff_nabla_zero (h : F.KappaSolution J κ) :
    CompactHermitianSymmetric F J ↔
      ∀ t ≤ 0, ∃ a ≤ t, ParallelCurvature (F.S.metric a) :=
  ⟨fun hs t ht => ⟨t,le_rfl,nabla_zero hs t ht⟩,compact_of_nabla_zero h⟩

end Symmetry
end AncientKRF
end
