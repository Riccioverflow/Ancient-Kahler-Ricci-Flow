import KRFRank.IndexOverlap

/-! # A rank overlap or a critical level deficit on a smaller fixed component -/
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

def FixedDeficit (h : StrictShrinker G J f) : Prop :=
  ∃ (t : ℝ) (x : M) (l : ℕ) (T : Finset M),
    gradFun G f x = 0 ∧ fixedDimension h t x = 2*l ∧ 0 < l ∧ 2*l < n ∧
    (∀ y ∈ T, gradFun G f y = 0 ∧ y ∈ fixedComponent (action h.kahler f t) x) ∧
    (∀ y ∈ fixedComponent (action h.kahler f t) x, gradFun G f y = 0 →
      ∃ i ∈ T, f i = f y ∧ complexNullity G y ≤ complexNullity G i) ∧
    ∑ i ∈ T, levelMultiplicity G i ≤ l

theorem FastSlice.deficit (H : FastSlice h p q r) (hm : n = 2*m)
    (hc : CriticalSelection G f S) (ha : WeightEnumeration G a) (hn : ¬ IndexOverlap h a) :
    FixedDeficit h := by
  classical
  rcases H.index_or_deficit hm hc ha with ⟨t,x,y,hx,hy,hl,hc',hle⟩|⟨t,x,hx,hne,hlt⟩
  · exact (hn (ha.overlap h (hc.critical x hx) (hc.critical y hy) hc' (.inl hl) hle)).elim
  have hx' := hc.critical x hx
  have hd : fixedDimension h t x < n := by
    obtain ⟨y,hy,hn⟩ : ∃ y ∈ S, y ∉ fixedComponent (action h.kahler f t) x := by
      by_contra! hh
      exact hne (Finset.ext fun y => mem_fixedSelection.trans
        ⟨And.left,fun hy => ⟨hy,hh y hy⟩⟩)
    obtain ⟨e,he,hu⟩ := ha x
    have hi := h.fixed_count hx' (hc.critical y hy) hn he hu
    rw [returning_card h hx' he hu] at hi
    exact lt_of_le_of_lt (Nat.le_add_right _ _) hi
  obtain ⟨l,hl⟩ : ∃ l, fixedDimension h t x = 2*l := by
    obtain ⟨u,hu⟩ := ha.even_falling h x t
    obtain ⟨v,hv⟩ := ha.even_rising h x t
    have := ha.dimension h hx' t
    exact ⟨fixedDimension h t x / 2,by omega⟩
  rw [← Finset.mul_sum] at hlt
  have hi : x ∈ fixedSelection h S t x := mem_fixedSelection.mpr
    ⟨hx,fixed_mem (action_fixed h.kahler hx' t)⟩
  have hs := Finset.single_le_sum (f := levelMultiplicity G) (fun _ _ => Nat.zero_le _) hi
  change complexNullity G x + 1 ≤ _ at hs
  refine ⟨t,x,l,fixedSelection h S t x,hx',hl,by omega,by omega,?_,?_,by omega⟩
  · intro y hy
    obtain ⟨hy,hc'⟩ := mem_fixedSelection.mp hy
    exact ⟨hc.critical y hy,hc'⟩
  intro y hy hy'
  obtain ⟨i,hi',he,hk⟩ := hc.covers y hy'
  refine ⟨i,mem_fixedSelection.mpr ⟨hi',?_⟩,he,hk y ⟨hy',rfl⟩⟩
  by_contra hno
  apply hn (ha.overlap_equal h hy' (hc.critical i hi') he.symm (t := t) ?_)
  unfold fixedComponent
  rw [← connectedComponentIn_eq hy]
  exact hno

theorem StrictShrinker.index_obstruction (h : StrictShrinker G J f) (hf : ∃ x y, f x ≠ f y)
    (ha : WeightEnumeration G a) : IndexOverlap h a ∨ FixedDeficit h := by
  obtain ⟨p,q,r,H⟩ := h.fast_slice hf
  obtain ⟨S,hc⟩ := h.selection
  have heven := Sphere.even_of_complex (show Eu →ₗ[ℝ] Eu from J p) (h.kahler.square p)
  rw [finrank_euclideanSpace_fin] at heven
  obtain ⟨m,hm⟩ := heven
  exact or_iff_not_imp_left.mpr (H.deficit (hm.trans (two_mul m).symm) hc ha)

end Soliton

end AncientKRF
end
