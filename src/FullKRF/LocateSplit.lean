import FullKRF.BlockMarking

/-! # Elimination rules for the list of geometric placements -/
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

namespace CompactBlock.Decomposition
variable {A B C : CompactBlock.{u}} (s : Split C A B) (l : Decomposition A)
    (r : Decomposition B) (P : Placement G J C)
omit [SigmaCompactSpace M]

omit [T2Space M]
theorem transport {V : Sort*} (f : ∀ {X : CompactBlock.{u}}, Placement G J X → V)
    {A B : CompactBlock.{u}} (h : A = B) (he : Placement G J A = Placement G J B)
    (y : Placement G J B) : f (id (he.mpr y)) = f y := by
  subst B
  rfl

theorem located_left {V : Sort*} (f : ∀ {X : CompactBlock.{u}}, Placement G J X → V)
    (j : Fin l.count) :
    f ((split s l r).locate P (Fin.castAdd r.count j)) =
      f (l.locate (P.left s) j) := by
  simp only [locate,Fin.addCases_left]
  exact transport f (Fin.append_left l.factor r.factor j) _ _

theorem located_right {V : Sort*} (f : ∀ {X : CompactBlock.{u}}, Placement G J X → V)
    (j : Fin r.count) :
    f ((split s l r).locate P (Fin.natAdd l.count j)) =
      f (r.locate (P.left s.swap) j) := by
  simp only [locate,Fin.addCases_right]
  exact transport f (Fin.append_right l.factor r.factor j) _ _


theorem located_forall (W : Fin (l.count + r.count) →
    ∀ {X : CompactBlock.{u}}, Placement G J X → Prop) :
    (∀ j, W j ((split s l r).locate P j)) ↔
      (∀ j, W (Fin.castAdd r.count j) (l.locate (P.left s) j)) ∧
      (∀ j, W (Fin.natAdd l.count j) (r.locate (P.left s.swap) j)) := by
  refine (Fin.forall_fin_add _).trans (and_congr ?_ ?_)
  · exact forall_congr' fun j => iff_of_eq (located_left s l r P (W _) j)
  · exact forall_congr' fun j => iff_of_eq (located_right s l r P (W _) j)

theorem located_sum (f : ∀ {X : CompactBlock.{u}}, Placement G J X → ℝ) :
    (∑ j, f ((split s l r).locate P j)) =
      (∑ j, f (l.locate (P.left s) j)) + ∑ j, f (r.locate (P.left s.swap) j) := by
  refine (Fin.sum_univ_add (a := l.count) (b := r.count) (fun j => f ((split s l r).locate P j))).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun j _ => located_left s l r P f j
  · exact Finset.sum_congr rfl fun j _ => located_right s l r P f j

end CompactBlock.Decomposition

end Paper
end AncientKRF
end
