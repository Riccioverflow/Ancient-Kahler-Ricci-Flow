import FullKRF.RealConclusion
import FullKRF.RealThree

/-! # The limit slices of Lemma 2.9(ii) in low dimensions -/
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
open RealBackward
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem LimitShrinker.moduli [ConnectedSpace M] (h : LimitShrinker G κ)
    (hc : Nonempty (RealPresentation G)) : InRealModuli G κ := by
  refine ⟨h.potential,h.nc,?_,hc⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  by_contra! hz
  apply h.nonflat x
  ext z
  have eq : z = vec4 (I := 𝓡 n) (z 0) (z 1) (z 2) (z 3) := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  exact neg_eq_zero.mp (hz x _ _ _ _)

theorem LimitShrinker.moduli_low [ConnectedSpace M] (h : LimitShrinker G κ)
    (hd : n ≤ 3) : InRealModuli G κ := by
  obtain ⟨_,hs⟩ := h.potential
  exact h.moduli (lemma_2_3_le_three hs hd)

theorem lemma_2_9_ii_moduli_low [ConnectedSpace M] (hd : n ≤ 3)
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (p : M) (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    ∃ (N : ℕ) (hp : ∀ i : ℕ, 0 < T (i+N))
      (hu : Tendsto (fun i : ℕ => T (i+N)) atTop atTop)
      (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M))
      (c : Seed (train h hi hp hu (fun _ => p))),
      CompleteLimit c ∧
      ∀ τ : ℝ, ∀ hτ : 0 < τ,
        InRealModuli (scaleMetric τ⁻¹ (inv_pos.mpr hτ) ((limit c).metric (-τ))) κ := by
  obtain ⟨N,hp,hu,hnz,htan,c,hc,hs⟩ := lemma_2_9_ii_slices h hi hn p T ht
  refine ⟨N,hp,hu,hnz,htan,c,hc,?_⟩
  let : ConnectedSpace (space c).M := c.targetConn
  intro τ hτ
  exact (hs τ hτ).moduli_low hd

end Paper
end AncientKRF
end
