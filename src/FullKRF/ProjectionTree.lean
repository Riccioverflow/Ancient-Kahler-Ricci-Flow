import FullKRF.FlatProjection
import FullKRF.ProjectionHol

/-! # The compact coordinates and the flat projection intertwine both complex structures -/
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

open CompactBlock Whole
def Placement.Complex {C : CompactBlock.{u}} (P : Placement G J C) : Prop :=
  ∀ x v, mfderiv (𝓡 n) (𝓡 C.d) P.proj x (J x v) =
    C.J (P.proj x) (mfderiv (𝓡 n) (𝓡 C.d) P.proj x v)

omit [SigmaCompactSpace M] [T2Space M] in
theorem CompactBlock.Decomposition.complex {C : CompactBlock.{u}} (S : Decomposition C)
    (P : Placement G J C) (h : P.Complex) : ∀ i, (S.locate P i).Complex := by
  induction S with
  | atom A he => exact fun _ => h
  | @split C A B s l r hl hr =>
    have hh := product_components (C := A) (J := C.J) (U := J) s.e
      (fun y w => B.J y w) s.holomorphic P.smooth_proj h
    apply (located_forall s l r P (fun _ {_} Q => Q.Complex)).mpr
    exact ⟨hl (P.left s) (fun x v => (hh x v).1),
      hr (P.left s.swap) (fun x v => (hh x v).2)⟩

theorem KahlerPresentation.complex_coordinates {m : ℕ} (P : KahlerPresentation F J m)
    (nc : F.Noncollapsed κ) (hs : ∀ x, F.S.scalar 0 x = 1) :
    (P.place nc hs).Complex ∧
      ∀ x v, mfderiv (𝓡 n) 𝓘(ℝ,CSpace (m-P.k)) P.flat x (J x v) =
        Complex.I • (show CSpace (m-P.k) from mfderiv (𝓡 n) 𝓘(ℝ,CSpace (m-P.k)) P.flat x v) := by
  have hj (x : M) (v : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) id x (J x v) = J (id x) (mfderiv (𝓡 n) (𝓡 n) id x v) := by
    rw [mfderiv_id]
    rfl
  have h := product_components (C := P.block nc hs) (J := J) (U := J) P.e
    (fun _ w => Complex.I • (show CSpace (m-P.k) from w)) P.holomorphic contMDiff_id hj
  exact ⟨fun x v => (h x v).1,fun x v => (h x v).2⟩


end Paper
end AncientKRF
end
