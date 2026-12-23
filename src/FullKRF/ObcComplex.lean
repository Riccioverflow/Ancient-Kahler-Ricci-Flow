import FullKRF.ObcContinuity
import FullKRF.Isotropic

/-! # Hermitian orthogonality and passage to the terminal slice -/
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

open Orthogonal TwoPlanes Harnack.Local

theorem OrthogonalBK.real (h : OrthogonalBK F J) (hk : F.Kahler J)
    (t : ℝ) (ht : t ≤ 0) (x : M) : WeakOrth (F.S.metric t) J x := by
  intro u v h₀ h₁
  have hj := hk t ht
  have he : (F.S.metric t).inner x u (J x v) = 0 := by
    rw [turn hj,h₁,neg_zero]
  have h' : BilinearOrthogonal (F.S.metric t) x (holVec (J x) u) (starVec (holVec (J x) v)) := by
    simp only [BilinearOrthogonal,holVec,starVec,neg_neg,map_neg,neg_apply,hj.orthogonal,
      (F.S.metric t).symm x u v,(F.S.metric t).symm x (J x u) v,h₀,h₁,he,neg_zero,add_zero,
      and_self]
  obtain ⟨r,hr,hc⟩ := h t ht x _ _ (holVec_isHol _ (hj.square x) u)
    (holVec_isHol _ (hj.square x) v) h'
  rw [complex_bisection (hj.identities x)] at hc
  have ha := congrArg Complex.re hc
  simp at ha
  linarith

theorem bk_through_zero (hk : F.Kahler J)
    (h : ∀ t < 0, ∀ x, NonnegBK (paperRm (F.S.metric t) x) (J x)) : F.HasBK J := by
  intro t ht x
  apply (complexBK_iff ((hk t ht).identities x)).mpr
  intro u v
  let τ := fun s : ℝ => min s 0
  have hc : Continuous τ := continuous_id.min continuous_const
  have he := bisec_cont F hk hc continuous_const (fun _ => min_le_right _ _)
    (slot_const t x u) (slot_const t x v)
  have hl : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  have hp := le_of_tendsto_of_tendsto tendsto_const_nhds
    (he.continuousWithinAt (s := Iio t)).tendsto
    (hl.mono fun s hs => h (τ s) ((min_le_left _ _).trans_lt (hs.trans_le ht)) x u v)
  change 0 ≤ bisec (paperRm (F.S.metric (min t 0)) x) (J x) u v at hp
  rwa [min_eq_left ht] at hp

end Paper
end AncientKRF
end
