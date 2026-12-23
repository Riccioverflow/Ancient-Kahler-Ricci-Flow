import KRFSphere.Barrier
import KRFSphere.Dimension
import KRFSplitting.Reaction
import KRFExperiment.TraceBound

/-! # The bounded noncompact Kähler shrinker has a Ricci-null direction -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF.Sphere
set_option maxHeartbeats 1600000
open scoped Eternal
open DifferentialGeometry.Geometry.Metric.RicciSoliton

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {n : ℕ} {P : PointedRiemannianManifold.{u} (𝓡 n)}
  {B : TangentJ (𝓡 n) P.M} {V : ℕ → TangentJ (𝓡 n) P.M}
variable {u : C^∞⟮𝓡 n, P.M; ℝ⟯}

/-- The Kähler reaction inequality suffices for the reciprocal-potential barrier.
Choose the scalar cutoff strictly above the uniform curvature bound. -/
theorem Shrinker.compact_of_positive (h : Shrinker P B u)
    (hp : ∀ (x : P.M) (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < ricciTensor P.metric x v v) :
    CompactSpace P.M := by
  let : ConnectedSpace P.M := h.connected
  let E := EuclideanSpace ℝ (Fin n)
  have hd : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
    constructor
    intro he
    obtain ⟨x,_,hx⟩ := h.nonflat
    exact hx (metricRm04At_eq_zero_of_finrank_le_one P.metric (by omega) x)
  obtain ⟨C,hC,hb⟩ := h.bounded
  let D := (Module.finrank ℝ E : ℝ)^2 * C
  have hD : 0 < D+1 := by unfold D; positivity
  have hs (x : P.M) : metricScalarAt P.metric x ≤ D :=
    (scalar_le_norm P.metric x).trans (mul_le_mul_of_nonneg_left (hb x) (sq_nonneg _))
  obtain ⟨d,hd'⟩ := gradientRicciSoliton_exists_normalized h.complete h.soliton zero_lt_one
  rw [scaleMetric_one_eq,div_one] at hd'
  obtain ⟨a,ha,hl⟩ := scalar_cutoff (D+1) hD hd'
    (fun x v => (h.kahler.contraction_bounds x (h.bk x) v).1) hp
  have hall : {x | u x ≤ D / a - d} = (Set.univ : Set P.M) := by
    apply eq_univ_of_forall
    intro x
    have hle := (hl x).trans (hs x)
    have hm : a * (u x + d) ≤ D := (min_le_iff.mp hle).resolve_left (by linarith)
    exact le_sub_iff_add_le.mpr ((le_div_iff₀ ha).mpr (by rwa [mul_comm]))
  exact isCompact_univ_iff.mp (hall ▸ h.sublevel (D / a - d))

/-- At a null direction the entire curvature tensor vanishes in that slot.
This uses no deformation or classification hypothesis. -/
theorem Shrinker.null_direction (h : Shrinker P B u) (hn : ¬CompactSpace P.M) :
    ∃ (x : P.M) (v : TangentSpace (𝓡 n) x), v ≠ 0 ∧
      ricciTensor P.metric x v v = 0 ∧
      (∀ a b c, paperRm P.metric x v a b c = 0) := by
  have hnp := mt h.compact_of_positive hn
  push Not at hnp
  obtain ⟨x,v,hv,hq⟩ := hnp
  have hr := ricci_nonneg h.kahler x (h.bk x) v
  rw [metricRicciAt_apply_eq_ricciTensor] at hr
  have h0 := le_antisymm hq hr
  exact ⟨x,v,hv,h0,(h.kahler.ricci_null_iff x (h.bk x) v).mp h0⟩

end AncientKRF.Sphere
end
