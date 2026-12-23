import KRFRank.IndexConflict
import KRFRank.ReturnRank
import KRFRank.ForcedPeriod

/-! # Selecting the fixed component where the count fails -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {L : List ℝ} {h : StrictShrinker G J f}

open Finset
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "Rk" => Module.finrank ℝ Eu
local notation "Tw" => TangentSpace I₁
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace


open DifferentialGeometry.Analysis.ODE

open Classical in
def fixedSelection (h : StrictShrinker G J f) (S : Finset M) (t : ℝ) (x : M) : Finset M :=
  S.filter fun y => y ∈ fixedComponent (action h.kahler f t) x

def fixedDimension (h : StrictShrinker G J f) (t : ℝ) (x : M) : ℕ :=
  Module.finrank ℝ (returnSpace (action h.kahler f t) x)

variable {S : Finset M} {a : M → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ}

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem mem_fixedSelection {x y : M} {t : ℝ} :
    y ∈ fixedSelection h S t x ↔ y ∈ S ∧ y ∈ fixedComponent (action h.kahler f t) x :=
  by classical exact Finset.mem_filter

omit [NeZero n] [SigmaCompactSpace M] in
theorem fixedSelection_zero (h : StrictShrinker G J f) (S : Finset M) (x : M) :
    fixedSelection h S 0 x = S := by
  have hi : (action h.kahler f 0 : M → M) = id :=
    funext (curveAt_zero _ (rotation_complete h.kahler f))
  ext y
  rw [mem_fixedSelection,hi]
  refine and_iff_left ?_
  exact isPreconnected_univ.subset_connectedComponentIn (Set.mem_univ x)
    (fun _ _ => rfl) (Set.mem_univ y)

theorem FastSlice.counts_fail (H : FastSlice h p q r) (hm : n = 2*m)
    (hc : CriticalSelection G f S)
    (ha : ∀ x ∈ S, ∑ i, a x i = (m:ℝ) - f x) :
    ∃ t x, x ∈ S ∧ ¬ OrderedCounts (fixedSelection h S t x) f
      (levelMultiplicity G) a t (fixedDimension h t x + 2) := by
  apply H.interval_conflict hm hc ha (fixedSelection h S) (fun t x => fixedDimension h t x + 2)
  · exact fun _ _ _ hy => (mem_fixedSelection.mp hy).1
  · exact fun t x hx => mem_fixedSelection.mpr ⟨hx,fixed_mem (action_fixed h.kahler (hc.critical x hx) t)⟩
  · intro t x y hx hy
    exact mem_fixedSelection.mpr ⟨hx,fixed_flip (action_fixed h.kahler (hc.critical x hx) t)
      (mem_fixedSelection.mp hy).2⟩
  intro x _
  refine ⟨fixedSelection_zero h S x, Nat.add_le_add_right ?_ 2⟩
  exact (returnSpace (action h.kahler f 0) x).finrank_le.trans_eq
    (show Module.finrank ℝ (Tw x) = n from finrank_euclideanSpace_fin)

end Soliton

end AncientKRF
end
