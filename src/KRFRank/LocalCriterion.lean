import KRFRank.SolitonCriterion
import KRFRank.SolitonConcentration

/-! # Concentration criterion on an arbitrary open neighborhood of the critical set -/
noncomputable section
open Bundle Manifold Filter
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
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false

variable [CompactSpace M] {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}
  {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {f : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
open DifferentialGeometry.Geometry.Operator
local notation "volP" => riemannianVolumeMeasure (𝓡 n) P.M P.metric
open Soliton

omit [ConnectedSpace M] in
theorem Blowdown.local_moment_four (hc : Blowdown F J κ p ht P B f V)
    (hd : n = 4) {u : Set P.M} (ho : IsOpen u)
    (hs : ∀ x, gradFun P.metric f x = 0 → x ∈ u) :
    Tendsto (fun ε => ∫ x in u, localTerm cubic ε P.metric f x ∂volP)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x - 2 ∂volP)) := by
  let : CompactSpace P.M := hc.compact.mpr inferInstance
  have hd' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by
    rw [finrank_euclideanSpace_fin,hd]
  have ht' := concentration hc.shrinker.soliton hc.normalized hc.shrinker.kahler hd'
    hc.shrinker.bk cubic_smooth ho (fun x hx _ => hs x hx)
  rw [cubic_deriv_two] at ht'
  exact ht'

theorem Blowdown.classification_iff_local_moment_four (hc : Blowdown F J κ p ht P B f V)
    (h : F.KappaSolution J κ) (hd : n = 4) (hu : Tendsto T atTop atTop)
    {u : Set P.M} (ho : IsOpen u) (hs : ∀ x, gradFun P.metric f x = 0 → x ∈ u) :
    Classification F J ↔
      ∀ δ : ℝ, 0 < δ → ∃ ε > (0 : ℝ), ε < δ ∧
        (∫ x in u, localTerm cubic ε P.metric f x ∂volP) < δ := by
  rw [hc.classification_iff_moment_four h hd hu]
  have hl := hc.local_moment_four hd ho hs
  constructor
  · intro hm δ hδ
    have hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
    obtain ⟨ε,hε,hb⟩ := (hi.and
      (hl.eventually (gt_mem_nhds (hm.trans_lt hδ)))).exists
    exact ⟨ε,hε.1,hε.2,hb⟩
  · intro hh
    by_contra! hpos
    obtain ⟨a,ha,ha'⟩ := exists_between hpos
    obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hl.eventually (lt_mem_nhds ha'))
    obtain ⟨ε,hε,hε',hl'⟩ := hh (min a b) (lt_min ha hb)
    have hx : a < ∫ x in u, localTerm cubic ε P.metric f x ∂volP :=
      hb' (show ε ∈ Ioo 0 b from ⟨hε,hε'.trans_le (min_le_right _ _)⟩)
    exact (not_lt_of_ge (min_le_left a b)) (hx.trans hl')

end Backward
end AncientKRF
end
