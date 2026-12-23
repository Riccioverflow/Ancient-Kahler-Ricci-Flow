import FullKRF.BlockPlacement
import FullKRF.ModelDecomposition

/-! # The initial compact leaf of a Kähler presentation -/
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

variable {m : ℕ}
open CompactBlock Whole

theorem KahlerPresentation.left_hol (P : KahlerPresentation F J m)
    (b : CSpace (m-P.k)) (x : P.A.X) (v : TangentSpace (𝓡 (2*P.k)) x) :
    mfderiv (𝓡 (2*P.k)) (𝓡 n) (fun a => P.e (a,b)) x (P.A.complex x v) =
      J (P.e (x,b)) (mfderiv (𝓡 (2*P.k)) (𝓡 n) (fun a => P.e (a,b)) x v) := by
  have hi : MDifferentiableAt (𝓡 (2*P.k)) ((𝓡 (2*P.k)).prod 𝓘(ℝ,CSpace (m-P.k)))
      (fun a : P.A.X => (a,b)) x := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hm := mfderiv_comp x (P.e.contMDiff.mdifferentiable (by simp) _) hi
  rw [mfderiv_prod_left] at hm
  have hj := P.holomorphic (x,b) (v,0)
  simp only [Cover.modelRotation,smul_zero] at hj
  change mfderiv _ _ (P.e ∘ fun a => (a,b)) x _ =
    J _ (mfderiv _ _ (P.e ∘ fun a => (a,b)) x _)
  rw [hm]
  exact hj

def KahlerPresentation.place (P : KahlerPresentation F J m)
    (nc : F.Noncollapsed κ) (hs : ∀ x, F.S.scalar 0 x = 1) :
    Placement (F.S.metric 0) J (P.block nc hs) :=
  Placement.rechart
    (ComplementChart.of_self.{u,0} (I := 𝓘(ℝ,CSpace (m-P.k))) (CSpace (m-P.k)) rfl)
    euclideanMetric P.e (P.metric 0 le_rfl) P.left_hol

end Paper
end AncientKRF
end
