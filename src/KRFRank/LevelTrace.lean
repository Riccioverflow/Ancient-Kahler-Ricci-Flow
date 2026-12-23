import KRFRank.CoverLevels

/-! # A weighted trace inequality with any finite choice of representatives -/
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


theorem list_of_levels {ι : Type*} (S : Finset ι) (a : ι → ℝ) (k : ι → ℕ) :
    ∃ L : List ℝ, L.length = ∑ i ∈ S, k i ∧
      L.sum = ∑ i ∈ S, (k i:ℝ) * a i ∧
      ∀ i ∈ S, SmoothRoot (rootsProduct L) (a i) (k i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i S hi ih =>
    obtain ⟨L,hl,hs,hr⟩ := ih
    let K := List.replicate (k i) (a i)
    refine ⟨L ++ K,?_,?_,?_⟩
    · simp [K,hl,hi,add_comm]
    · simp [K,hs,hi,nsmul_eq_mul,add_comm]
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa only [List.append_nil] using rootsProduct_root L [] (a j) (k j)
    rw [show rootsProduct (L ++ K) = _ from funext (rootsProduct_append L K)]
    exact (hr j hj).mul (rootsProduct_smooth K)

variable {S : Finset M} {z : M → ℕ}

theorem FastSlice.level_trace (H : FastSlice h p q r) (hm : n = 2*m)
    (hc : ∀ x, gradFun G f x = 0 → ∃ i ∈ S, f i = f x ∧ z i < m ∧
      ∀ y ∈ criticalLevel G f (f x), Module.finrank ℝ (weightSpace G y 0) ≤ 2*z i)
    (hle : ∑ i ∈ S, (z i + 1) ≤ m + 1) :
    ∑ i ∈ S, ((z i:ℝ) + 1) * ((m:ℝ) - f i) < 0 := by
  obtain ⟨L,hl,hs,hr⟩ := list_of_levels S f (fun i => z i + 1)
  have hh : CoversLevels G f m L := by
    intro x hx
    obtain ⟨i,hi,he,hz,hk⟩ := hc x hx
    exact ⟨z i,hz,hk,he ▸ hr i hi⟩
  have he := (H.roots_count hm hh).antisymm (hl.trans_le hle)
  have hp := H.roots_sum hm hh he.symm
  rw [hs] at hp
  simp only [Nat.cast_add,Nat.cast_one] at hp
  have hl' := congrArg (Nat.cast : ℕ → ℝ) (hl.symm.trans he.symm)
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_one] at hl'
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hl']
  exact sub_neg.mpr hp

end Soliton

end AncientKRF
end
