import FullKRF.Factorwise

/-! # Conservation of normalization and persistence of all large leaves -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


variable {m : ℕ} {Q : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}

theorem lemma_3_5_extraction (Q : ℕ → PointedModel.{u} n m κ) :
    ∃ D, Nonempty (Factorwise Q D) := by
  choose D hD using fun i => (Q i).model.marking
  exact ⟨D,lemma_3_5_factorwise hD⟩

namespace Factorwise
variable (c : Factorwise Q D)

abbrev A := c.I.factor c.marked c.flows

theorem scales (j : Fin c.I.k) :
    Tendsto (fun i => (D (c.I.σ i)).s (c.I.idx i j)) atTop (𝓝 (c.L j).scalar) :=
  (c.conv j).scalar.congr' (Eventually.of_forall (c.I.scalar c.marked c.flows j))

theorem sum : ∑ j, (c.L j).scalar = 1 := by
  have h := tendsto_finsetSum Finset.univ fun j _ => (c.conv j).scalar
  apply tendsto_nhds_unique h
  exact tendsto_const_nhds.congr' (Eventually.of_forall
    (fun i => (c.I.scalar_sum c.marked c.flows i).symm))

theorem bounds (j : Fin c.I.k) : (c.L j).scalar ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (c.conv j).scalar
    (Eventually.of_forall (fun i => ⟨(c.A j i).positive.le,(c.A j i).upper⟩))

theorem maximal : 1 / (m:ℝ) ≤ (c.L c.I.top).scalar := by
  apply ge_of_tendsto (c.scales c.I.top)
  exact Eventually.of_forall (fun i => by rw [c.I.maximal]; exact (D _).max_lower)

theorem top_positive : 0 < (c.L c.I.top).scalar := by
  have hm := (Q 0).model.min_dim
  have h : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact lt_of_lt_of_le (by positivity) c.maximal

theorem flat {j : Fin c.I.k} (hz : (c.L j).scalar = 0) :
    ComplexEuclidean (c.L j).F (c.L j).J (c.L j).p :=
  ((c.L j).shape.resolve_right (fun h => h.1.ne' hz)).2

theorem large {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, ∀ j, a ≤ (D (c.I.σ i)).s (c.I.idx i j) →
      a ≤ (c.L j).scalar ∧ CompactSpace (c.L j).X ∧
      ∃ e : (c.L j).X ≃ₘ⟮𝓡 (c.I.dim j),𝓡 (c.I.dim j)⟯ (c.A j i).X,
        ⇑e = ⇑((c.conv j).chart i) ∧ e (c.L j).p = (c.A j i).p := by
  refine eventually_all.mpr (fun j => ?_)
  by_cases h : a ≤ (c.L j).scalar
  · have hp := ha.trans_le h
    filter_upwards [(c.conv j).entire hp] with i hi _
    obtain ⟨e,he,hp',_⟩ := hi
    exact ⟨h,(c.L j).compact hp,e,he,hp'⟩
  · filter_upwards [(c.scales j).eventually (gt_mem_nhds (lt_of_not_ge h))] with i hi hi'
    exact False.elim (not_lt_of_ge hi' hi)

end Factorwise

end Paper
end AncientKRF
end
