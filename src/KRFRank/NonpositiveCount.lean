import KRFRank.OpenFixed

/-! # Counting the returned nonpositive directions for either sign of the potential -/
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



def signedCount {ι : Type*} [Fintype ι] (a : ι → ℝ) (σ t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => σ*a i ≤ 0 ∧ Real.cos (a i*t) = 1).card

theorem signedCount_split {ι : Type*} [Fintype ι] (a : ι → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    signedCount a σ t =
      (Finset.univ.filter fun i => σ*a i < 0 ∧ Real.cos (a i*t) = 1).card +
      (Finset.univ.filter fun i => a i = 0).card := by
  classical
  let S := Finset.univ.filter fun i => σ*a i < 0 ∧ Real.cos (a i*t) = 1
  let Z := Finset.univ.filter fun i => a i = 0
  have hu : (Finset.univ.filter fun i => σ*a i ≤ 0 ∧ Real.cos (a i*t) = 1) = S ∪ Z := by
    ext i
    by_cases hi : a i = 0
    · simp [S,Z,hi]
    simp [S,Z,hi,le_iff_lt_or_eq,hσ]
  have hd : Disjoint S Z := by
    simp only [S,Z,Finset.disjoint_left,Finset.mem_filter,Finset.mem_univ,true_and]
    intro i hi he
    rw [he,mul_zero] at hi
    exact lt_irrefl _ hi.1
  rw [signedCount,hu,Finset.card_union_of_disjoint hd]

omit [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M] [NeZero n] in
theorem WeightEnumeration.signed_count {a : M → Fin Rk → ℝ} (ha : WeightEnumeration G a)
    (x : M) (t : ℝ) :
    signedCount (a x) 1 t = fallingCount (a x) t + Module.finrank ℝ (weightSpace G x 0) ∧
    signedCount (a x) (-1) t = risingCount (a x) t + Module.finrank ℝ (weightSpace G x 0) := by
  obtain ⟨e,he,hd⟩ := ha x
  rw [signedCount_split _ one_ne_zero,signedCount_split _ (neg_ne_zero.mpr one_ne_zero),
    weight_count he hd]
  simp only [one_mul,neg_one_mul,neg_lt_zero]
  exact ⟨rfl,rfl⟩

end Soliton

end AncientKRF
end
