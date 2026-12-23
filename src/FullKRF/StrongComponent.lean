import FullKRF.ProjectedMetric
import FullKRF.UniformDirection
import FullKRF.InteriorExtraction
import FullKRF.ChartAssignment

/-! # Convergence in the fixed frames gives the estimates in the original marked charts -/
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
open ChartPoint Jet
variable (p : Interior.{u} n m κ ε) (i : Fin p.P.P.count) (j : Fin p.Q.P.count)
    {δ : ℝ} {d k : ℕ} {b c : ℝ} {A : PointedFactor.{u} d b} {C : PointedFactor.{u} k c}
    (U : LeafFrame A p.P.P p.src.model.p i) (W : LeafFrame C p.Q.P p.tgt.model.p j)

theorem strong_frame
    (ha : ∀ v, |p.tgt.jet.Q ((p.src.direction U).L v) - A.unitForm v v| ≤ δ * A.unitForm v v)
    (hb : ∀ v,
      let f := (p.src.direction U).component (p.tgt.direction W)
      |C.unitForm (f v) (f v) - A.unitForm v v| ≤ δ * A.unitForm v v)
    (hc : ∀ v, A.unitForm v v ≤ 1 → ∀ w, A.unitForm w w ≤ 1 →
      let f := (p.src.direction U).component (p.tgt.direction W)
      |C.unitForm (C.complex (f v)) (f w) - A.unitForm (A.complex v) w| ≤ δ) :
    p.Strong i j δ := by
  have hu (v) : p.src.metric i (U.L v) (U.L v) = A.unitForm v v := U.metric _ _
  have hw (v) : p.tgt.metric j (W.L v) (W.L v) = C.unitForm v v := W.metric _ _
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨v,rfl⟩ := U.L.surjective v
    rw [p.total_frame i U,hu]
    linarith only [(abs_le.mp (ha v)).2]
  · intro v
    obtain ⟨v,rfl⟩ := U.L.surjective v
    rw [part,p.project_frame i j U W,hu,hw]
    linarith only [(abs_le.mp (hb v)).1]
  · intro v hv w hw'
    obtain ⟨v,rfl⟩ := U.L.surjective v
    obtain ⟨w,rfl⟩ := U.L.surjective w
    rw [hu] at hv hw'
    rw [p.project_frame i j U W,p.project_frame i j U W]
    let f := (p.src.direction U).component (p.tgt.direction W)
    exact (congrArg₂ (fun x y : ℝ => |x-y|) (p.tgt.omega_frame j W (f v) (f w))
      (p.src.omega_frame i U v w)).trans_le (hc v hv w hw')

variable {e : ℕ → ℝ} {q : ∀ i, Interior.{u} n m κ (e i)}
    (L : leftModels q) (hl : L.Fixed) (R : rightModels q) (hr : R.Fixed)
    {l : Ultrafilter ℕ}

theorem eventually_strong
    (H : Related (fun i => (q i).src.jet) (fun i => (q i).tgt.jet) l)
    (j : Fin L.k) (k : Fin R.k)
    (F : (L.ref j).Identification (R.ref k))
    (hf : Converges (dir L hl j) (dir R hr k) F.L.toLinearMap l) (hδ : 0 < δ) :
    ∀ᶠ i in l, (q i).Strong (L.idx i j) (R.idx i k) δ := by
  filter_upwards [ambient_estimate (dir L hl j) H hδ,
    projected_estimate (dir L hl j) (dir R hr k) hf hδ,
    form_estimate (dir L hl j) (dir R hr k) hf hδ] with i ha hb hc
  exact (q i).strong_frame _ _ (frame L hl j i) (frame R hr k i) ha hb hc

end Interior
end Overlap

end Paper
end AncientKRF
end
