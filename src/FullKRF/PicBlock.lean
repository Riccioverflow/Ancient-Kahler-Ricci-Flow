import FullKRF.PicIrreducibleTransport
import KRFRank.BlockAgreement

/-! # Orthogonal projections with vanishing mixed sectional curvatures -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

structure Block (G : SmoothRiemannianMetric Iₙ M) {x : M}
    (P : TangentSpace Iₙ x →L[ℝ] TangentSpace Iₙ x) : Prop where
  symm : ∀ u v, G.inner x (P u) v = G.inner x u (P v)
  idem : ∀ u, P (P u) = P u
  mixed : ∀ u v, paperRm G x (P u) (v - P v) (P u) (v - P v) = 0

omit [SigmaCompactSpace M]
theorem block_of_invariant {W : Submodule ℝ Tx}
    (hi : ∀ a b, ∀ ⦃z⦄, z ∈ W → operator G x a b z ∈ W) :
    ∃ P : EndX, Block G (x := x) P ∧ ∀ w : Tx, P w = w ↔ w ∈ W := by
  obtain ⟨L,hL⟩ := exists_projector G W
  let P := L.toContinuousLinearMap
  have he (w : Tx) : P w = w ↔ w ∈ W := by
    change L w = w ↔ _
    refine ⟨fun h => h ▸ (hL w).1,fun hw => ?_⟩
    by_contra hn
    have hp := G.pos x _ (sub_ne_zero.mpr hn)
    rw [map_sub (G.inner x),sub_apply,(hL w).2 _ (W.sub_mem (hL w).1 hw),sub_self] at hp
    exact lt_irrefl _ hp
  refine ⟨P,⟨?_,fun w => (he _).mpr (hL w).1,?_⟩,he⟩
  · intro u v
    change G.inner x (L u) v = G.inner x u (L v)
    rw [G.symm,← (hL v).2 _ (hL u).1,G.symm,(hL u).2 _ (hL v).1]
  intro u v
  rw [paperRm,eq_inner_riem,neg_eq_zero,map_sub,sub_apply,sub_eq_zero]
  exact ((hL v).2 _ (hi _ _ (hL u).1)).symm

theorem Block.transport (hp : Block G (x := x) P) (ha : PreservesZero G (x := x) (y := y) A) :
    Block G (x := y) (TwoPlanes.carry (x := x) (y := y) A P) := by
  constructor
  · intro u v
    obtain ⟨u,rfl⟩ := A.surjective u
    obtain ⟨v,rfl⟩ := A.surjective v
    rw [carry_action,carry_action,ha.metric,ha.metric,hp.symm]
  · intro u
    obtain ⟨u,rfl⟩ := A.surjective u
    rw [carry_action,carry_action,hp.idem]
  intro u v
  obtain ⟨u,rfl⟩ := A.surjective u
  obtain ⟨v,rfl⟩ := A.surjective v
  rw [carry_action,carry_action,← map_sub]
  exact (ha.real _ _).mpr (hp.mixed _ _)

theorem Block.eq_of_close (hp : Block G (x := x) P) (hq : Block G (x := x) Q)
    (hc : ∀ u, P (Q u) = Q (P u))
    {f : Fin rnk → Tx} (hf : ∀ i j, G.inner x (f i) (f j) = if i = j then 1 else 0)
    (he : ∑ i : Fin rnk, ∑ j : Fin rnk, |G.inner x (P (f i)) (f j) - G.inner x (Q (f i)) (f j)| < 1) :
    P = Q := by
  have h (R : EndX) (hr : Block G (x := x) R) : NullBlock G 0 (x := x) R := by
    refine ⟨hr.symm,hr.idem,fun u v => ?_⟩
    simp only [bisec,Pi.zero_apply,LinearMap.zero_apply]
    exact zero₂ (Eternal.algebraic G x) _ _ _
  exact (h P hp).eq_of_close (h Q hq) hc (f := f) hf he

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
