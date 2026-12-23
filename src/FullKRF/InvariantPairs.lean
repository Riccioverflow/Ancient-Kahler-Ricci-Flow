import FullKRF.CurvatureStable
import FullKRF.TangentComplex
import KRFRank.BlockIrreducible

/-! # Every complex subspace invariant under curvature is invariant under the zero-pair algebra -/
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

open CurvatureTrace TwoPlanes KahlerIdentities
omit [SigmaCompactSpace M]
variable {x : M} {W : Submodule ℝ (TangentSpace (𝓡 n) x)}

theorem zero_mixed (hk : IsKahler G J) (hw : Rigidity.Stable (operator G x) W)
    (hj : ∀ v ∈ W, J x v ∈ W)
    {v z : TangentSpace (𝓡 n) x} (hv : v ∈ W) (hz : ∀ w ∈ W, G.inner x z w = 0) :
    bisec (paperRm G x) (J x) v z = 0 := by
  have h' (w) (h : w ∈ W) : G.inner x (J x z) w = 0 := by
    have he : G.inner x (J x z) w = -G.inner x z (J x w) := (tangent_complex hk x).skew z w
    rw [he,hz _ (hj _ h),neg_zero]
  rw [(hk.identities x).b_sectional,paperRm,paperRm,eq_inner_riem,eq_inner_riem]
  change -G.inner x z (operator G x v z v) +
    -G.inner x (J x z) (operator G x v (J x z) v) = 0
  rw [hz _ (hw _ _ _ hv),h' _ (hw _ _ _ hv),neg_zero,zero_add]

theorem invariant_pairs (hk : IsKahler G J) (hw : Rigidity.Stable (operator G x) W)
    (hj : ∀ v ∈ W, J x v ∈ W) :
    Holonomy.Invariant (pairAlgebra G J x) W := by
  intro A hA v hv
  obtain ⟨P,hP⟩ := exists_projector G W
  have hp := (hP (A v)).1
  let z := A v - P (A v)
  have hz (w) (h : w ∈ W) : G.inner x z w = 0 := by
    unfold z
    rw [map_sub,sub_apply,(hP _).2 _ h,sub_self]
  have h₁ := hA.1.2 v z (zero_mixed hk hw hj hv hz)
  have hh : z = 0 := by
    by_contra hn
    have hh := G.pos x z hn
    have h₀ : G.inner x z (A v - P (A v)) = 0 := by rw [map_sub,h₁,hz _ hp,sub_zero]
    exact hh.ne' h₀
  exact (sub_eq_zero.mp (show A v - P (A v) = 0 from hh)).symm ▸ hp

end Paper
end AncientKRF
end
