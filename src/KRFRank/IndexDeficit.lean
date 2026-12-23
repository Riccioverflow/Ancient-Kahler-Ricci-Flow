import KRFRank.WeightEnumeration

/-! # Either Morse index order fails or a proper fixed component has too few representatives -/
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


variable {S : Finset M} {a : M → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ}

omit [SigmaCompactSpace M] in
theorem fixedDimension_eq {t : ℝ} (hx : gradFun G f p = 0)
    (hy : q ∈ fixedComponent (action h.kahler f t) p) :
    fixedDimension h t q = fixedDimension h t p := by
  have hp := action_fixed h.kahler hx t
  exact le_antisymm (return_rank h.kahler h.soliton (fixed_apply hy) (fixed_flip hp hy))
    (return_rank h.kahler h.soliton hp hy)

omit [SigmaCompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem fixedDimension_le (h : StrictShrinker G J f) (t : ℝ) (p : M) :
    fixedDimension h t p ≤ n :=
  (returnSpace (action h.kahler f t) p).finrank_le.trans_eq
    (show Module.finrank ℝ (Tw p) = n from finrank_euclideanSpace_fin)

theorem FastSlice.index_or_deficit (H : FastSlice h p q r) (hm : n = 2*m)
    (hc : CriticalSelection G f S) (ha : WeightEnumeration G a) :
    (∃ (t : ℝ) (x y : M), x ∈ S ∧ y ∈ S ∧ f x < f y ∧
      y ∈ fixedComponent (action h.kahler f t) x ∧
      fallingCount (a y) t < fallingCount (a x) t + 2*levelMultiplicity G x) ∨
    (∃ (t : ℝ) (x : M), x ∈ S ∧ fixedSelection h S t x ≠ S ∧
      ∑ y ∈ fixedSelection h S t x, 2*levelMultiplicity G y < fixedDimension h t x + 2) := by
  obtain ⟨t,x,hx,hbad⟩ := H.counts_fail hm hc (fun i hi => ha.trace h hm (hc.critical i hi))
  by_cases hl : ∑ y ∈ fixedSelection h S t x, 2*levelMultiplicity G y < fixedDimension h t x + 2
  · refine .inr ⟨t,x,hx,fun he => ?_,hl⟩
    rw [he] at hl
    exact hl.not_ge ((Nat.add_le_add_right (fixedDimension_le h t x) 2).trans (H.selection_size hm hc))
  left
  by_contra hn
  have hs : fixedSelection h S t x ⊆ S := fun _ hy => (mem_fixedSelection.mp hy).1
  refine hbad ⟨hc.inj.mono hs,?_,?_,le_of_not_gt hl⟩
  · intro y hy z hz hlt
    have hy' := (mem_fixedSelection.mp hy).2
    have hz' := (mem_fixedSelection.mp hz).2
    apply le_of_not_gt
    intro hd
    refine hn ⟨t,y,z,hs hy,hs hz,hlt,?_,hd⟩
    unfold fixedComponent
    rw [← connectedComponentIn_eq hy']
    exact hz'
  intro y hy
  exact (ha.dimension h (hc.critical y (hs hy)) t).trans
    (congrArg (· + 2) (fixedDimension_eq (h := h) (hc.critical x hx) (mem_fixedSelection.mp hy).2))

end Soliton

end AncientKRF
end
