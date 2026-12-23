import KRFRank.Positive
import KRFRank.Compact

/-! # The dimension of the factor is the actual Ricci rank on every time slice -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology

namespace AncientKRF.Product
open Descent Whole
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {P : AncientFlow 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {κ : ℝ}
variable {d k : ℕ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

local notation "C" k => 𝓘(ℝ,CSpace k)

private theorem rank_by_kernel {V W X : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup X] [Module ℝ X] (L : V →ₗ[ℝ] V) (D : (W × X) ≃ₗ[ℝ] V)
    (he : ∀ z, D z ∈ L.ker ↔ z.1 = 0) :
    Module.finrank ℝ L.range = Module.finrank ℝ W := by
  let f := (LinearMap.fst ℝ W X).comp D.symm.toLinearMap
  have hs : Function.Surjective f := by
    intro y
    refine ⟨D (y,0),?_⟩
    change (D.symm (D (y,0))).1 = _
    rw [D.symm_apply_apply]
  have hk : L.ker = f.ker := by
    ext v
    obtain ⟨z,rfl⟩ := D.surjective v
    rw [he,LinearMap.mem_ker]
    change _ ↔ (D.symm (D z)).1 = 0
    rw [D.symm_apply_apply]
  have hr := L.finrank_range_add_finrank_ker
  rw [hk] at hr
  have hh := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at hh
  omega

theorem Models.rank {c : ℝ} {B : RicciFactor.{u} d c} (m : Models B k P J)
    (h : P.KappaSolution J κ) (t : ℝ) (ht : t ≤ 0) (p : M) :
    ricciRank (P.S.metric t) p = d := by
  obtain ⟨e,_,he⟩ := m
  obtain ⟨x,rfl⟩ := e.surjective p
  let D : (EuclideanSpace ℝ (Fin d) × CSpace k) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ,E) (e x) :=
    (e.mfderivToContinuousLinearEquiv (by decide) x).toLinearEquiv
  refine (rank_by_kernel (ricciSharp (P.S.metric t) (e x)).toLinearMap D ?_).trans
    finrank_euclideanSpace_fin
  intro z
  have r := ricciTensor_cross (P.S.metric t) e x z z
  rw [he t ht,ricciTensor_productMetric,euclideanMetric_ricciTensor,add_zero] at r
  change ricciTensor (B.flow.S.metric t) x.1 z.1 z.1 =
    ricciTensor (P.S.metric t) (e x) (D z) (D z) at r
  change D z ∈ (ricciSharp (P.S.metric t) (e x)).ker ↔ _
  rw [(h.kahler t ht).sharp_null_iff _ (h.bk t ht _),← r]
  constructor
  · exact fun hz => Classical.byContradiction fun hn => (B.positive t ht x.1 _ hn).ne' hz
  · intro hz
    rw [hz,map_zero]

end AncientKRF.Product
end
