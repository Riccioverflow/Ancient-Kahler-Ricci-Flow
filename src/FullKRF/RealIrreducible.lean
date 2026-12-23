import FullKRF.PicReducible
import FullKRF.ShrinkInduction

/-! # Real zero planes on shrinkers and reducibility on every noncompact Type I slice -/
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

open Isotropic.Deform Isotropic.Deform.Jacobi Symmetry

theorem CompactShrink.symmetric_real_null (C : CompactShrink.{u} n)
    {x z : C.X} (hi : IrreducibleAt C.g x) (hz : RealNull C.g z) : GlobalSymmetry C.g := by
  by_cases hd : n ≤ 3
  · exact C.symmetric_low hd
  let : NeZero n := ⟨by omega⟩
  exact global_of_compact_parallel C.soliton.complete
    (shrinker_parallel_of_real_null C.soliton C.pic hi (by omega) hz)

omit [SigmaCompactSpace M] in
theorem positive_sectional_of_no_real_null (hp : ∀ x, PIC2 (paperRm G x))
    (hn : ∀ x, ¬ RealNull G x) : HasPositiveSectionalCurvature G := by
  intro x a b hab
  have h : 0 < paperRm G x a b a b :=
    (hp x).plane (Eternal.algebraic G x) a b |>.lt_of_ne
      (fun he => hn x ⟨a,b,gram_determinant_pos G x a b hab,he.symm⟩)
  have he := (Eternal.algebraic G x).anti_last a b b a
  rw [paperRm] at he
  linarith only [he,h]

theorem CompactShrink.Obstruction.positive_of_irreducible {C : CompactShrink.{u} n}
    (h : C.Obstruction) {x : C.X} (hi : IrreducibleAt C.g x) :
    HasPositiveSectionalCurvature C.g := by
  apply positive_sectional_of_no_real_null C.pic
  exact fun _ hz => h.varies (C.symmetric_real_null hi hz).parallel

theorem RealKappa.reducible [ConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (ht : t < 0)
    (hd : 3 ≤ n) (x : M) : ¬ IrreducibleAt (F.S.metric t) x := by
  let : NeZero n := ⟨by omega⟩
  intro hir
  have hn : Nonflat F := by
    by_contra hh
    unfold Nonflat at hh
    push Not at hh
    obtain ⟨v,hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    have he := FlatModel.ricci_zero (g := F.S.metric t) (hh t ht.le) x v v
    rw [metricRicciAt_apply_eq_ricciTensor] at he
    exact (hir.positive (h.pic t ht.le x) (by omega) v hv).ne' he
  exact reducible_noncompact h hi hn ht hd x hir

end Paper
end AncientKRF
end
