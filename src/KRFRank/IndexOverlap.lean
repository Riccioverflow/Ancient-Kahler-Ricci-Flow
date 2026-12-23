import KRFRank.IndexDeficit
import KRFRank.FixedCount
import KRFRank.EvenTurns

/-! # Dimensions of the descending and ascending spaces in a fixed component -/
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
  {t : ℝ} {x y : M}

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M] in
theorem WeightEnumeration.even_falling (ha : WeightEnumeration G a) (h : StrictShrinker G J f)
    (x : M) (t : ℝ) : Even (fallingCount (a x) t) := by
  obtain ⟨e,he,hv⟩ := ha x
  have hl := (paired_spectrum h.kahler he hv).even_sum
    (fun z => if z < 0 ∧ Real.cos (z*t) = 1 then 1 else 0)
  simp only [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one,Int.even_natCast] at hl
  exact hl

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M] in
theorem WeightEnumeration.even_rising (ha : WeightEnumeration G a) (h : StrictShrinker G J f)
    (x : M) (t : ℝ) : Even (risingCount (a x) t) := by
  obtain ⟨e,he,hv⟩ := ha x
  have hl := (paired_spectrum h.kahler he hv).even_sum
    (fun z => if 0 < z ∧ Real.cos (z*t) = 1 then 1 else 0)
  simp only [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one,Int.even_natCast] at hl
  exact hl

def IndexOverlap (h : StrictShrinker G J f) (a : M → Fin Rk → ℝ) : Prop :=
  ∃ (t : ℝ) (x y : M), gradFun G f x = 0 ∧ gradFun G f y = 0 ∧
    y ∈ fixedComponent (action h.kahler f t) x ∧
    (f x < f y ∨ (f x = f y ∧ ∃ s, y ∉ fixedComponent (action h.kahler f s) x)) ∧
    fixedDimension h t x ≤
      (fallingCount (a x) t + Module.finrank ℝ (weightSpace G x 0)) +
      (risingCount (a y) t + Module.finrank ℝ (weightSpace G y 0))

omit [SigmaCompactSpace M] in
theorem WeightEnumeration.overlap (ha : WeightEnumeration G a) (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (hc : y ∈ fixedComponent (action h.kahler f t) x)
    (he : f x < f y ∨ (f x = f y ∧ ∃ s, y ∉ fixedComponent (action h.kahler f s) x))
    (hle : fallingCount (a y) t < fallingCount (a x) t + 2*levelMultiplicity G x) :
    IndexOverlap h a := by
  refine ⟨t,x,y,hx,hy,hc,he,?_⟩
  obtain ⟨d,hd⟩ := ha.even_falling h x t
  obtain ⟨b,hb⟩ := ha.even_falling h y t
  have hm := ha.dimension h hy t
  rw [fixedDimension_eq (h := h) hx hc] at hm
  rw [nullity_double h.kahler,nullity_double h.kahler]
  unfold levelMultiplicity at hle hm
  omega

omit [SigmaCompactSpace M] in
theorem WeightEnumeration.overlap_equal (ha : WeightEnumeration G a) (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (he : f x = f y) (hd : y ∉ fixedComponent (action h.kahler f t) x) :
    IndexOverlap h a := by
  have hm (p q : M) : q ∈ fixedComponent (action h.kahler f 0) p := by
    have hh : q ∈ fixedSelection h {q} 0 p := by rw [fixedSelection_zero]; simp
    exact (mem_fixedSelection.mp hh).2
  rcases le_total (fallingCount (a y) 0) (fallingCount (a x) 0) with hl|hl
  · exact ha.overlap h hx hy (hm x y) (.inr ⟨he,t,hd⟩) (by unfold levelMultiplicity; omega)
  exact ha.overlap h hy hx (hm y x)
    (.inr ⟨he.symm,t,fun hh => hd (fixed_flip (action_fixed h.kahler hy t) hh)⟩)
    (by unfold levelMultiplicity; omega)

end Soliton

end AncientKRF
end
