import KRFRank.ReturnCardinal
import KRFRank.FixedSelection

/-! # Weight frames and the exact dimension in the interval formula -/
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

theorem FastSlice.selection_size (H : FastSlice h p q r) (hm : n = 2*m)
    (hc : CriticalSelection G f S) : n+2 ≤ ∑ i ∈ S, 2*levelMultiplicity G i := by
  classical
  rw [← Finset.mul_sum]
  by_contra! hlt
  obtain ⟨L,hl,_,hr⟩ := list_of_levels S f (levelMultiplicity G)
  have hh : CoversLevels G f m L := by
    intro x hx
    obtain ⟨i,hi,hix,hy⟩ := hc.covers x hx
    refine ⟨complexNullity G i,?_,?_,hix ▸ hr i hi⟩
    · have hu := Finset.single_le_sum (f := levelMultiplicity G) (fun _ _ => Nat.zero_le _) hi
      change complexNullity G i + 1 ≤ _ at hu
      omega
    intro y h'
    rw [nullity_double h.kahler]
    exact Nat.mul_le_mul_left _ (hy y h')
  have := H.roots_count hm hh
  omega

def WeightEnumeration (G : SmoothRiemannianMetric (𝓡 n) M) (a : M → Fin Rk → ℝ) : Prop :=
  ∀ x, ∃ e : Module.Basis (Fin Rk) ℝ (Tw x),
    (∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) ∧ ∀ i, Weight G x (e i) (a x i)

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M] in
theorem StrictShrinker.enumerate (h : StrictShrinker G J f) :
    ∃ a, WeightEnumeration G a := by
  choose e a he ha using weight_basis h.kahler h.positive
  exact ⟨a,fun x => ⟨e x,he x,ha x⟩⟩

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M] in
theorem WeightEnumeration.trace (ha : WeightEnumeration G a) (h : StrictShrinker G J f)
    (hm : n = 2*m) {x : M} (hx : gradFun G f x = 0) :
    ∑ i, a x i = (m:ℝ) - f x := by
  obtain ⟨e,he,hv⟩ := ha x
  have hh := weight_trace he hv
  rw [critical_scalar h.normalized hx, show (Rk:ℝ) = 2*m by
    rw [finrank_euclideanSpace_fin,hm,Nat.cast_mul,Nat.cast_ofNat]] at hh
  linarith

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem WeightEnumeration.dimension (ha : WeightEnumeration G a) (h : StrictShrinker G J f)
    {x : M} (hx : gradFun G f x = 0) (t : ℝ) :
    fallingCount (a x) t + 2*levelMultiplicity G x + risingCount (a x) t =
      fixedDimension h t x + 2 := by
  obtain ⟨e,he,hv⟩ := ha x
  have hh := returning_split (a x) t
  rw [returning_card h hx he hv,weight_count he hv,nullity_double h.kahler] at hh
  unfold levelMultiplicity fixedDimension
  omega

end Soliton

end AncientKRF
end
