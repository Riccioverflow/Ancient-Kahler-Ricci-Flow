import FullKRF.ProductBlocks
import FullKRF.ProductManifold
import FullKRF.LimitDecomposition

/-! # Lemma 3.5 in product convergence coordinates -/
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


open Whole
variable {m : ℕ} {Q : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}

namespace Factorwise
variable (c : Factorwise Q D)

open CompactBlock TwoPlanes

/-- Smooth convergence in product charts. On an open neighborhood of
each compact set the exact pullbacks have zero mixed terms, Euclidean
last block, and j-th blocks depending only on x_j. All orders of
convergence for these blocks are specified by 'smooth'. -/
structure SmoothProduct : Prop where
  manifold : IsManifold c.model ∞ c.W
  flat_pos : 0 < c.flatDim
  dimension : (∑ j, c.I.dim j) + 2*c.flatDim = n
  based : ∀ i, c.origin ∈ (c.productChart i).source ∧ c.productChart i c.origin = (c.src i).p
  targets : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
    riemannianClosedBallOf (c.src i).H (c.src i).p R ⊆ (c.productChart i).target
  pull : ∀ K : Set c.W, IsCompact K →
    ∀ᶠ i in atTop, ∃ U : Set c.W, IsOpen U ∧ K ⊆ U ∧ U ⊆ (c.productChart i).source ∧
      ∀ x ∈ U, c.Pullbacks i x
  smooth : ∀ j, MetricCInfConvergenceOnCompacts (c.conv j).G (c.L j).g (c.L j).g ∧
    Parallel.SmoothCharts (c.conv j).L (c.L j).J
  scales : ∀ j, Tendsto (fun i => (c.data i).s (c.I.idx i j)) atTop (𝓝 (c.L j).scalar)
  normalized : ∑ j, (c.L j).scalar = 1
  factors : ∀ j, ((c.L j).scalar = 0 ∧ ComplexEuclidean (c.L j).F (c.L j).J (c.L j).p) ∨
    (∃ (hp : 0 < (c.L j).scalar) (S : Decomposition (c.block j hp)),
      (∑ i, (S.factor i).scalar = (c.L j).scalar) ∧
      ∀ i, NoCompactSplit (S.factor i).g ∧ SimplyConnectedSpace (S.factor i).X ∧
        CompactHermitianSymmetric (S.factor i).F (S.factor i).J)
  global_factors : ∀ᶠ i in atTop, ∀ j, 0 < (c.L j).scalar →
    (c.φ i j).source = univ ∧ (c.φ i j).target = univ ∧
    (∀ x, c.Agrees i j x) ∧ ∃ e : (c.L j).X ≃ₘ⟮𝓡 (c.I.dim j),𝓡 (c.leaf i j).d⟯ (c.leaf i j).X,
      ⇑e = ⇑(c.φ i j) ∧ e (c.L j).p = c.projection i j (c.src i).p

theorem smooth_product : c.SmoothProduct := by
  refine ⟨c.manifold,(c.coord 0).pos,?_,fun i => ⟨c.origin_mem i,c.forward_base i⟩,
    fun _ hr => c.targets hr,fun _ hk => c.product_pullbacks hk,
    fun j => ⟨(c.conv j).metric,(c.conv j).complex⟩,c.scales,c.sum,c.split_limit,c.entire⟩
  refine Eq.trans (congrArg (· + 2*c.flatDim) ?_) (c.coord 0).dimension
  refine Eq.trans ?_ (Equiv.sum_comp (c.I.idx 0) (fun a => ((c.data 0).B a).d))
  exact Finset.sum_congr rfl fun j _ => (c.I.fixed 0 j).symm

end Factorwise

theorem lemma_3_5_marked (hd : ∀ i, ProductMarking (Q i).J m κ (D i)) :
    ∃ c : Factorwise Q D, c.SmoothProduct := by
  obtain ⟨c⟩ := lemma_3_5_factorwise hd
  exact ⟨c,c.smooth_product⟩

/-- Lemma 3.5, with the compact and Euclidean factors, global convergence
on every positive-limit compact factor, and a simultaneous pointed
limit in the normalized model class. -/
theorem lemma_3_5 (Q : ℕ → PointedModel.{u} n m κ) :
    ∃ D, ∃ c : Factorwise Q D, c.SmoothProduct := by
  obtain ⟨D,⟨c⟩⟩ := lemma_3_5_extraction Q
  exact ⟨D,c,c.smooth_product⟩

end Paper
end AncientKRF
end
