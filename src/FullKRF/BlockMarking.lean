import FullKRF.ChildPlacement
import FullKRF.PresentationPlacement
import FullKRF.MarkedFactors

/-! # Marking every occurrence of an irreducible factor in the product -/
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
variable {C : CompactBlock.{u}}
omit [SigmaCompactSpace M]

/-- Locate each occurrence by following its branch in the product tree. -/
def locate (S : Decomposition C) (P : Placement G J C) (i : Fin S.count) :
    Placement G J (S.factor i) := by
  induction S with
  | atom A h => exact P
  | split s l r hl hr =>
    refine Fin.addCases (m := l.count) (n := r.count) ?_ ?_ i
    · intro j
      change Placement G J (Fin.append l.factor r.factor (Fin.castAdd r.count j))
      rw [Fin.append_left]
      exact hl (P.left s) j
    · intro j
      change Placement G J (Fin.append l.factor r.factor (Fin.natAdd l.count j))
      rw [Fin.append_right]
      exact hr (P.left s.swap) j

variable {m : ℕ}

def marking (S : Decomposition C) (P : Placement G J C) (hd : C.d ≤ 2*m)
    (hs : C.scalar = 1) (j : Fin S.count)
    (hj : ∀ i, (S.factor i).scalar ≤ (S.factor j).scalar) : MarkedFactors G J m where
  count := S.count
  card := by have := S.twice_count; omega
  s i := (S.factor i).scalar
  pos i := ((S.factor i).einstein (S.each i)).1
  sum := S.scalar_sum.trans hs
  top := j
  maximal := hj
  B i := (S.locate P i).leaf
  einstein i := by
    have hl : 2 ≤ (S.factor i).d := by
      obtain ⟨d,h⟩ := (S.factor i).even
      have := NeZero.ne (S.factor i).d
      omega
    exact ⟨hl,(S.dim_le i).trans hd,fun x v => ((S.factor i).einstein (S.each i)).2 x v v⟩
  L i := (S.factor i).d / 2
  dim i := by
    change 2 * ((S.factor i).d / 2) = (S.factor i).d
    obtain ⟨d,h⟩ := (S.factor i).even
    omega
  K i := (S.factor i).J
  kahler i := (S.factor i).sol.kahler 0 le_rfl
  holomorphic i := (S.locate P i).holomorphic

end CompactBlock.Decomposition

end Paper
end AncientKRF
end
