import FullKRF.BlockAssoc
import FullKRF.BlockSwap

/-! # Realizing a subfactor with all the complementary coordinates fixed -/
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

open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open CompactBlock

namespace Placement
omit [SigmaCompactSpace M]
variable {A B C : CompactBlock.{u}} (P : Placement G J C) (s : Split C A B)

def insert : (A.X × B.X × P.Z) ≃ₘ⟮(𝓡 A.d).prod ((𝓡 B.d).prod (𝓡 P.l)),𝓡 n⟯ M :=
  ((regroup A B P.l P.Z).trans (s.e.prodCongrCross
    (Diffeomorph.refl (𝓡 P.l) P.Z ∞))).trans P.e

omit [T2Space M] in
theorem insert_metric :
    pullbackMetricCross G (P.insert s) = A.g.prod (B.g.prod P.h) := by
  have he : pullbackMetricCross C.g s.e = A.g.prod B.g := s.metric 0 le_rfl
  unfold insert
  rw [← pullbackMetricCross_trans,P.metric,← pullbackMetricCross_trans,
    pullbackMetricCross_prodCongrCross,he,pullbackMetricCross_refl,reassociate]

omit [T2Space M] in
theorem insert_hol (z : B.X × P.Z) (x : A.X) (v : TangentSpace (𝓡 A.d) x) :
    mfderiv (𝓡 A.d) (𝓡 n) (fun a => P.insert s (a,z)) x (A.J x v) =
      J (P.insert s (x,z)) (mfderiv (𝓡 A.d) (𝓡 n) (fun a => P.insert s (a,z)) x v) := by
  let f := fun a : A.X => s.e (a,z.1)
  let g := fun y : C.X => P.e (y,z.2)
  have hf : MDifferentiableAt (𝓡 A.d) (𝓡 C.d) f x :=
    (s.e.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 C.d) (𝓡 n) g (f x) :=
    (P.e.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  change mfderiv (𝓡 A.d) (𝓡 n) (g ∘ f) x (A.J x v) =
    J (g (f x)) (mfderiv (𝓡 A.d) (𝓡 n) (g ∘ f) x v)
  rw [mfderiv_comp_apply x hg hf,mfderiv_comp_apply x hg hf]
  have hh : mfderiv (𝓡 A.d) (𝓡 C.d) f x (A.J x v) =
      C.J (f x) (mfderiv (𝓡 A.d) (𝓡 C.d) f x v) := s.left_hol z.1 x v
  rw [hh]
  exact P.hol z.2 (f x) _

def left : Placement G J A := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin B.d) × EuclideanSpace ℝ (Fin P.l)) (B.X × P.Z) :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin B.d)) (EuclideanSpace ℝ (Fin P.l))) (B.X × P.Z))
  let : IsManifold ((𝓡 B.d).prod (𝓡 P.l)) ∞ (B.X × P.Z) := inferInstance
  exact rechart
    (ComplementChart.of_self.{u,u} (I := (𝓡 B.d).prod (𝓡 P.l)) (B.X × P.Z)
      (by rw [modelWithCornersSelf_prod]))
    (B.g.prod P.h) (P.insert s) (P.insert_metric s) (P.insert_hol s)

end Placement

end Paper
end AncientKRF
end
