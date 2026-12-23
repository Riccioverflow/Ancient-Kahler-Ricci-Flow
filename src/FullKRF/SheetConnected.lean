import FullKRF.SheetMetric
import FullKRF.UniformInterior

/-! # Propagation of the selected target over the whole connected source factor -/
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

theorem large_start (h : p.Large i j) :
    (D.point (p.P.P.proj i p.src.model.p)).Large i j := by
  have aux (w : p.P.D.C.U) (he : w = p.z) (hw : w.val ∈ p.Q.D.C.U) :
      ({p with z := w, mem := hw} : Interior.{u} n m κ ε).Large i j := by
    subst w
    exact h
  exact aux ⟨_,D.S.in_chart _⟩ (Subtype.ext D.start_map) (D.domain _)

theorem propagate (hg : ∀ p : Interior.{u} n m κ ε, p.Good a r δ) (hi : a ≤ p.P.P.s i)
    (hd : δ ≤ 1/8) (hs : p.Strong i j δ) :
    ∀ u, (D.point u).Strong i j δ := by
  let E := {u : (p.P.P.B i).X | (D.point u).Large i j}
  have hc : IsOpen Eᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨k,hk⟩ := (hg (D.point u)).find (i := i) hi
    have hn : j ≠ k := by
      intro he
      subst k
      exact hu (hk.large hd)
    filter_upwards [(D.large_open k).mem_nhds (show (D.point u).Large i k from hk.large hd)]
      with v hv
    intro he
    exact hn (he.eq ((hg (D.point v)).upgrade hi hd hv) hd)
  have hb : p.P.P.proj i p.src.model.p ∈ E := by
    exact D.large_start (hs.large hd)
  have he : E = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,D.large_open j⟩ ⟨_,hb⟩
  intro u
  exact (hg (D.point u)).upgrade hi hd (show u ∈ E by rw [he]; exact mem_univ _)

end Sheet
end Interior
end Overlap

end Paper
end AncientKRF
end
