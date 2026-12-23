import FullKRF.ShrinkFinite
import FullKRF.RealScalar
import DifferentialGeometry.Geometry.Metric.RicciSoliton.MunteanuWangCompactness
import DifferentialGeometry.Geometry.Curvature.Metric.SectionalCone

/-! # A noncompact weakly PIC₂ shrinker has a nonzero Ricci null direction -/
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
omit [SigmaCompactSpace M] in
theorem PIC2.sectional_cone (x : M) (h : PIC2 (paperRm G x)) :
    metricRm04At G x ∈ tensor04SectionalNonnegativeCone (I := 𝓡 n) (M := M) := by
  rw [metricRm04At_mem_tensor04SectionalNonnegativeCone_iff]
  intro v w
  have ha := Eternal.algebraic G x
  have he : metricRm04StandardAt G x v w w v = paperRm G x v w v w :=
    neg_injective (ha.anti_last v w w v)
  rw [he]
  exact h.plane ha _ _

variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

/-- The Munteanu–Wang compactness step under the curvature assumption
of Lemma 2.3. -/
theorem RicciShrinker.compact_of_pos (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x))
    (hr : ∀ x (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < ricciTensor G x v v) :
    CompactSpace M := by
  by_cases hn : n = 0
  · let : Subsingleton M := singleton_of_dim_zero hn
    infer_instance
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  exact normalizedGradientRicciSoliton_compactSpace_of_sectionalNonnegative_ricci_pos
    h.dg (fun x => (hp x).sectional_cone x) hr

theorem RicciShrinker.null_direction (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M) :
    ∃ x, ∃ v : TangentSpace (𝓡 n) x, v ≠ 0 ∧ ∀ w, ricciTensor G x v w = 0 := by
  have he : ¬ ∀ x (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < ricciTensor G x v v :=
    fun hh => hn (h.compact_of_pos hp hh)
  push Not at he
  obtain ⟨x,v,hv,hle⟩ := he
  have hr : RealPropagation.RicNonneg G x := (hp x).ricci x
  have hz := hr v
  rw [metricRicciAt_apply_eq_ricciTensor] at hz
  refine ⟨x,v,hv,fun w => ?_⟩
  have hh := hr.cauchy v w
  rw [le_antisymm hle hz,zero_mul] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

end Paper
end AncientKRF
end
