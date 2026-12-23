import FullKRF.DistinctProjection

/-! # Recentring the two comparison maps at every point of a source leaf -/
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

structure Sheet (p : Interior.{u} n m κ ε) (i : Fin p.P.P.count) where
  S : p.P.Leaf i
  base : S.base = p.z
  domain : ∀ u, S.map u ∈ p.Q.D.C.U

namespace Sheet
variable (D : Sheet p i)

def point (u : (p.P.P.B i).X) : Interior.{u} n m κ ε :=
  { p with z := ⟨D.S.map u,D.S.in_chart u⟩, mem := D.domain u }

theorem start_map : D.S.map (p.P.P.proj i p.src.model.p) = p.z.val := by
  let u := p.P.P.proj i p.src.model.p
  have h : p.P.image (D.S.map u) = p.P.image p.z.val := by
    rw [show p.P.image (D.S.map u) = _ from p.P.D.C.ambient_apply ⟨_,D.S.in_chart u⟩,
      D.S.image,D.base,show p.P.image p.z.val = _ from p.P.D.C.ambient_apply p.z]
    exact (p.P.P.B i).leaf_self _
  exact p.P.D.C.ambient.injOn (D.S.in_chart u) p.z.property h

theorem src_point (u : (p.P.P.B i).X) :
    (D.point u).src.model.p = (p.P.P.B i).leaf p.src.model.p u := by
  have h := D.S.image u
  rw [D.base] at h
  exact h

theorem at_source (u : (p.P.P.B i).X) :
    p.P.P.proj i (D.point u).src.model.p = u := by
  rw [D.src_point]
  exact congrArg Prod.fst ((p.P.P.B i).e.symm_apply_apply (u,((p.P.P.B i).e.symm p.src.model.p).2))

def map (u : (p.P.P.B i).X) := p.Q.image (D.S.map u)

theorem at_target (u : (p.P.P.B i).X) : D.map u = (D.point u).tgt.model.p :=
  p.Q.D.C.ambient_apply ⟨D.S.map u,D.domain u⟩

theorem map_start : D.map (p.P.P.proj i p.src.model.p) = p.tgt.model.p := by
  rw [map,D.start_map]
  exact p.Q.D.C.ambient_apply p.tgt.z

theorem smooth : ContMDiff (𝓡 (p.P.P.B i).d) (𝓡 n) ∞ D.map := by
  intro u
  have hx : D.S.map u ∈ p.Q.D.C.ambient.source := D.domain u
  exact (p.Q.D.C.ambient.contMDiffOn_toFun.contMDiffAt
    (p.Q.D.C.ambient.open_source.mem_nhds hx)).comp u (D.S.smooth u)

def toFactor (j : Fin p.Q.P.count) : (p.P.P.B i).X → (p.Q.P.B j).X :=
  p.Q.P.proj j ∘ D.map

theorem smooth_proj (j : Fin p.Q.P.count) :
    ContMDiff (𝓡 (p.P.P.B i).d) (𝓡 (p.Q.P.B j).d) ∞ (D.toFactor j) :=
  (p.Q.P.proj_smooth j).comp D.smooth

end Sheet
end Interior
end Overlap

end Paper
end AncientKRF
end
