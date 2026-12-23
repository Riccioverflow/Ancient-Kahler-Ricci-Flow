import FullKRF.ShrinkVolume
import FullKRF.ShrinkOrder

/-! # Lemma 2.4 for all dimensions and arbitrary normalized shrinkers -/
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
open Factor
open DifferentialGeometry.Geometry.Comparison.Volume

theorem uniform_shrinker_volume (n : ℕ) [NeZero n] :
    ShrinkVolumeBound.{u} n (upperBall n (orbitRadius n + testRadius n)).toReal := by
  intro X _ _ _ _ _ _ g f h x hx
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace (𝓡 n) X
  let : T3Space X := inferInstance
  let : T2Space (TangentBundle (𝓡 n) X) := inferInstance
  have hv := volume_at_min h.dg hx (add_pos (orbitRadius_pos n) (testRadius_pos n))
  rw [finrank_euclideanSpace_fin] at hv
  exact ENNReal.toReal_mono (upperBall_finite _ _) hv

/-- A bound chosen before the manifold, metric, potential and basepoint. -/
def groupBound (n : ℕ) (κ : ℝ) : ℝ :=
  max 1 ((upperBall n (orbitRadius n + testRadius n)).toReal / (κ * testRadius n ^ n))

theorem groupBound_pos (n : ℕ) (κ : ℝ) : 0 < groupBound n κ :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem RicciShrinker.order_le [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}
    (h : RicciShrinker G f) (nc : SliceNoncollapsed G κ) (p : M) :
    (Nat.card (FundamentalGroup M p) : ℝ) ≤ groupBound n κ := by
  by_cases hn : n = 0
  · let : Subsingleton M := singleton_of_dim_zero hn
    let : SimplyConnectedSpace M := inferInstance
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,Nat.cast_one]
    exact le_max_left _ _
  let : NeZero n := ⟨hn⟩
  exact h.order_of_volume nc p (uniform_shrinker_volume n)

theorem lemma_2_4 (n : ℕ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        [IsManifold (𝓡 n) ∞ X] [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
        {g : SmoothRiemannianMetric (𝓡 n) X} {f : C^∞⟮𝓡 n,X;ℝ⟯},
        RicciShrinker g f → SliceNoncollapsed g κ → ∀ p : X,
          Finite (FundamentalGroup X p) ∧ (Nat.card (FundamentalGroup X p) : ℝ) ≤ C := by
  refine ⟨groupBound n κ,groupBound_pos _ _,?_⟩
  intro X _ _ _ _ _ _ g f h nc p
  exact ⟨h.finite_pi_one nc p,h.order_le nc p⟩

end Paper
end AncientKRF
end
