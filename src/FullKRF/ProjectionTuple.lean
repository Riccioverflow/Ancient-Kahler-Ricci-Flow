import FullKRF.LocateSplit
import FullKRF.SplitProjections

/-! # Independently prescribing all factors in one decomposition -/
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
variable {C : CompactBlock.{u}} (S : Decomposition C) (P : Placement G J C)
omit [SigmaCompactSpace M] [T2Space M]

theorem same (x y : M) : P.proj x = P.proj y ↔
    ∀ i, (S.locate P i).proj x = (S.locate P i).proj y := by
  induction S with
  | atom A h => exact ⟨fun he _ => he,fun he => he (0 : Fin 1)⟩
  | split s l r hl hr =>
    refine (P.split_eq s x y).trans ?_
    exact (and_congr (hl (P.left s)) (hr (P.left s.swap))).trans
      (located_forall s l r P (fun _ {_} Q => Q.proj x = Q.proj y)).symm

theorem select_points (q : Fin S.count → M) :
    ∃ x, ∀ i, (S.locate P i).proj x = (S.locate P i).proj (q i) := by
  induction S with
  | atom A h =>
    refine ⟨q (0 : Fin 1),?_⟩
    intro i
    have h : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [h]
  | split s l r hl hr =>
    obtain ⟨x,hx⟩ := hl (P.left s) (fun j => q (Fin.castAdd r.count j))
    obtain ⟨y,hy⟩ := hr (P.left s.swap) (fun j => q (Fin.natAdd l.count j))
    obtain ⟨z,hz,hz'⟩ := P.combine s x y
    refine ⟨z,(located_forall s l r P (fun j {_} Q => Q.proj z = Q.proj (q j))).mpr ?_⟩
    exact ⟨fun j => ((l.same _ z x).mp hz j).trans (hx j),
      fun j => ((r.same _ z y).mp hz' j).trans (hy j)⟩

theorem select [Nonempty M] (v : ∀ i, (S.factor i).X) :
    ∃ x, ∀ i, (S.locate P i).proj x = v i := by
  choose q hq using fun i => (S.locate P i).surjective (v i)
  obtain ⟨x,hx⟩ := S.select_points P q
  exact ⟨x,fun i => (hx i).trans (hq i)⟩

end CompactBlock.Decomposition

end Paper
end AncientKRF
end
