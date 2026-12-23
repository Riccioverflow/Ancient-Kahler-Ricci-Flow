import KRFRank.CriticalSelection
import KRFRank.ReturnIntervals

/-! # Why interval counts on every fixed component force the potential to be constant -/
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

def levelMultiplicity (G : SmoothRiemannianMetric (𝓡 n) M) (x : M) : ℕ :=
  complexNullity G x + 1

theorem FastSlice.trace_negative (H : FastSlice h p q r) (hm : n = 2*m)
    (hc : CriticalSelection G f S)
    (ha : ∀ x ∈ S, ∑ i, a x i = (m:ℝ) - f x)
    (hs : ∑ x ∈ S, 2*levelMultiplicity G x ≤ n+2) :
    ∑ x ∈ S, (levelMultiplicity G x:ℝ) * ∑ i, a x i < 0 := by
  have hl : ∑ i ∈ S, (complexNullity G i + 1) ≤ m + 1 := by
    unfold levelMultiplicity at hs
    rw [← Finset.mul_sum] at hs
    omega
  have he (x : M) (hx : x ∈ S) : complexNullity G x < m := by
    obtain ⟨a,v,hv,hw,hpos,_⟩ := H.slower (hc.critical x hx)
    have hne : weightSpace G x 0 ≠ ⊤ := by
      intro heq
      have he : Weight G x v 0 := weight_mem.mp (heq.symm ▸ Submodule.mem_top : v ∈ weightSpace G x 0)
      have hh := hw.symm.trans he
      rw [sub_zero] at hh
      exact (abs_pos.mp hpos) (by linarith only [smul_left_injective ℝ (unit_nonzero hv) hh])
    have hi := Submodule.finrank_lt hne
    rw [nullity_double h.kahler,show Module.finrank ℝ (Tw x) = n from finrank_euclideanSpace_fin] at hi
    omega
  have hn := H.level_trace hm (S := S) (z := complexNullity G) (fun x hx => by
    obtain ⟨i,hi,hix,hy⟩ := hc.covers x hx
    refine ⟨i,hi,hix,he _ hi,fun y h' => ?_⟩
    rw [nullity_double h.kahler]
    exact Nat.mul_le_mul_left _ (hy y h')) hl
  refine lt_of_eq_of_lt (sum_congr rfl ?_) hn
  intro x hx
  rw [ha x hx,levelMultiplicity,Nat.cast_add,Nat.cast_one]

theorem FastSlice.interval_conflict (H : FastSlice h p q r) (hm : n = 2*m)
    (hc : CriticalSelection G f S)
    (ha : ∀ x ∈ S, ∑ i, a x i = (m:ℝ) - f x)
    (C : ℝ → M → Finset M) (D : ℝ → M → ℕ)
    (hs : ∀ t x, C t x ⊆ S) (hr : ∀ t x, x ∈ S → x ∈ C t x)
    (he : ∀ t x y, x ∈ S → y ∈ C t x → x ∈ C t y)
    (h0 : ∀ x ∈ S, C 0 x = S ∧ D 0 x ≤ n+2) :
    ∃ t x, x ∈ S ∧ ¬ OrderedCounts (C t x) f (levelMultiplicity G) a t (D t x) := by
  classical
  by_contra! hbad
  obtain ⟨x,hx,_⟩ := hc.covers p H.lower
  have h := hbad 0 x hx
  rw [(h0 x hx).1] at h
  have hu := sum_intervals (a := fun y => fallingCount (a y) 0)
    (w := fun y => 2*levelMultiplicity G y) (D := n+2) h.inj h.order
    (fun y hy => Nat.le_trans (Nat.le_add_right _ _) ((h.dim y hy).trans_le (h0 x hx).2))
  apply (H.trace_negative hm hc ha hu).ne
  let B := fun (t : ℝ) (x : M) => if x ∈ S then C t x else ∅
  have hh (t : ℝ) (x : M) (hx : x ∈ S) : B t x = C t x := ite_eq_left hx
  refine sum_return_intervals S f _ _ B ?_ ?_ ?_ ?_
  · intro t x
    unfold B
    split
    · exact hs _ _
    exact empty_subset _
  · intro t x hx
    rw [hh t x hx]
    exact hr _ _ hx
  · intro t x y hy
    by_cases hx : x ∈ S
    · rw [hh t x hx] at hy
      rw [hh t y (hs t x hy)]
      exact he t x y hx hy
    simp [B,hx] at hy
  intro t x hx
  rw [hh t x hx]
  exact ⟨_,hbad t x hx⟩

end Soliton

end AncientKRF
end
