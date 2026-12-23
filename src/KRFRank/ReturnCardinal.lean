import KRFRank.CriticalSelection
import KRFRank.ReturnRank
import KRFRank.ReturnIntervals

/-! # The number of returning directions equals the fixed tangent dimension -/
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


open Submodule Module

omit [SigmaCompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem returning_card (h : StrictShrinker G J f) (hp : gradFun G f p = 0)
    {e : Module.Basis (Fin Rk) ℝ (Tw p)} {a : Fin Rk → ℝ}
    (he : ∀ i j, G.inner p (e i) (e j) = if i = j then 1 else 0)
    (ha : ∀ i, Weight G p (e i) (a i)) (t : ℝ) :
    (Finset.univ.filter fun i => Real.cos (a i*t) = 1).card =
      Module.finrank ℝ (returnSpace (action h.kahler f t) p) := by
  classical
  let S := Finset.univ.filter fun i => Real.cos (a i*t) = 1
  let B : S → Tw p := fun i => e i.val
  have hi : LinearIndependent ℝ B := e.linearIndependent.comp _ Subtype.val_injective
  have hs : Submodule.span ℝ (Set.range B) = returnSpace (action h.kahler f t) p := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hc := (Finset.mem_filter.mp i.property).2
      have hsin := Real.sin_sq_add_cos_sq (a i.val*t)
      rw [hc] at hsin
      apply mem_returnSpace.mpr
      unfold B
      rw [(ha _).linearization h.kahler h.soliton hp,hc,
        show Real.sin (a i.val*t) = 0 by nlinarith,one_smul,zero_smul,add_zero]
    intro v hv
    have hw := (turns_zero (J := J)).mpr hv
    rw [← orth_coordinates e he v]
    apply Submodule.sum_mem
    intro i _
    by_cases hia : Real.cos (a i*t) = 1
    · have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hia⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,him⟩,rfl⟩)
    have hz : G.inner p (e i) v = 0 := by
      rw [G.symm]
      by_contra hn
      have hh := (ha i).spin_angle (hk := h.kahler) (t := t) (θ := 0) h.soliton hp hw hn
      exact hia (by rwa [sub_zero] at hh)
    rw [hz,zero_smul]
    exact Submodule.zero_mem _
  have hdim := finrank_span_eq_card hi
  rw [hs,Fintype.card_coe] at hdim
  exact hdim.symm

theorem returning_split {ι : Type*} [Fintype ι] (a : ι → ℝ) (t : ℝ) :
    fallingCount a t + (Finset.univ.filter (fun i => a i = 0)).card + risingCount a t =
    (Finset.univ.filter fun i => Real.cos (a i*t) = 1).card := by
  classical
  let N := Finset.univ.filter fun i => a i < 0 ∧ Real.cos (a i*t) = 1
  let Z := Finset.univ.filter fun i => a i = 0
  let P := Finset.univ.filter fun i => 0 < a i ∧ Real.cos (a i*t) = 1
  have hu : N ∪ Z ∪ P = Finset.univ.filter fun i => Real.cos (a i*t) = 1 := by
    ext i
    rcases lt_trichotomy (a i) 0 with h|h|h
    · simp [N,Z,P,h,h.ne,h.not_gt]
    · simp [N,Z,P,h]
    simp [N,Z,P,h,h.ne',h.not_gt]
  have hn : Disjoint N Z := by
    simp only [N,Z,Finset.disjoint_left,Finset.mem_filter,Finset.mem_univ,true_and]
    exact fun _ hi => hi.1.ne
  have hp : Disjoint (N ∪ Z) P := by
    simp only [N,Z,P,Finset.disjoint_left,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    rintro i (hi|hi) hi'
    · exact hi.1.not_gt hi'.1
    exact hi'.1.ne hi.symm
  rw [← hu,card_union_of_disjoint hp,card_union_of_disjoint hn]
  rfl

end Soliton

end AncientKRF
end
