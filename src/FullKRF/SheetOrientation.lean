import FullKRF.SheetMetric
import FullKRF.CompactInverse

/-! # The transition projected onto a matched factor is a diffeomorphism with positive signed Jacobian -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}
namespace Interior
variable {p : Interior.{u} n m κ ε} {i : Fin p.P.P.count} {j : Fin p.Q.P.count}
    {δ a r : ℝ}
namespace Sheet
variable (D : Sheet p i)

open FormPower

theorem diffeo (hd : δ ≤ 1/8) (he : p.P.SameMetric p.Q i j)
    (hs : ∀ u, (D.point u).Strong i j δ) :
    ∃ f : (p.P.P.B i).X ≃ₘ⟮𝓡 (p.P.P.B i).d,𝓡 (p.Q.P.B j).d⟯ (p.Q.P.B j).X,
      ⇑f = D.toFactor j := by
  have hn : (p.P.P.B i).d = (p.Q.P.B j).d := by
    rw [← p.P.P.dim,he.dim,p.Q.P.dim]
  let : SimplyConnectedSpace (p.Q.P.B j).X := (p.right.irreducible j).2
  apply diffeomorph_of_lower (p.P.P.B i).g (p.Q.P.B j).g (D.smooth_proj j)
    hn (show 0 < 1-δ by linarith)
  intro u v
  exact (congrArg ((1-δ) * ·) (D.source_metric u v v).symm).trans_le
    (((hs u).lower v).trans_eq (D.part_metric u v j))

theorem source_form (u : (p.P.P.B i).X) (v w : Space (p.P.P.B i).d) :
    (D.point u).src.omega i v w = form (p.P.P.B i).g (p.P.P.K i) u v w := by
  change (p.P.P.B i).g.inner (p.P.P.proj i (D.point u).src.model.p)
    (p.P.P.K i (p.P.P.proj i (D.point u).src.model.p) v) w = _
  rw [D.at_source,form_apply]

theorem target_form (u : (p.P.P.B i).X) (v w : Space (p.P.P.B i).d)
    (j : Fin p.Q.P.count) :
    (D.point u).tgt.omega j ((D.point u).projected i j v) ((D.point u).projected i j w) =
    pull (n := (p.P.P.B i).d) (p.Q.P.B j).g (p.Q.P.K j) (D.toFactor j) u v w := by
  change (p.Q.P.B j).g.inner (p.Q.P.proj j (D.point u).tgt.model.p)
    (p.Q.P.K j (p.Q.P.proj j (D.point u).tgt.model.p) ((D.point u).projected i j v))
    ((D.point u).projected i j w) = _
  rw [← D.at_target,D.projected_deriv,D.projected_deriv]
  rfl

theorem oriented (hδ : 0 < δ) (hd : δ ≤ 1/8) (hc : cost m * δ < 1)
    (hs : ∀ u, (D.point u).Strong i j δ)
    {f : (p.P.P.B i).X ≃ₘ⟮𝓡 (p.P.P.B i).d,𝓡 (p.Q.P.B j).d⟯ (p.Q.P.B j).X}
    (hf : ⇑f = D.toFactor j) :
    Oriented (p.P.P.kahler i) (p.P.P.dim i) (p.Q.P.B j).g (p.Q.P.K j) f := by
  intro u
  rw [hf]
  have hl : p.P.P.L i ≤ m := by
    have hh := (p.P.P.einstein i).upper
    have := p.P.P.dim i
    omega
  refine lt_of_lt_of_le (show (0:ℝ) < 1-cost m*δ by linarith) ?_
  suffices h : |density (p.P.P.kahler i) (p.P.P.dim i) u
      (pull (p.Q.P.B j).g (p.Q.P.K j) (D.toFactor j) u) - 1| ≤ cost m * δ by
    linarith only [(abs_le.mp h).1]
  apply density_error _ _ _ _ hl hδ.le (by linarith)
  intro v w hv hw
  rw [← D.source_form,← D.target_form]
  exact (hs u).form v ((D.source_metric _ _ _).trans_le hv) w ((D.source_metric _ _ _).trans_le hw)

end Sheet
end Interior
end Overlap

end Paper
end AncientKRF
end
