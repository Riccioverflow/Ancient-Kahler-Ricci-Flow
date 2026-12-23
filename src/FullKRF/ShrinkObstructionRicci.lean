import FullKRF.PicRowEinstein
import FullKRF.RealEarlyFive
import FullKRF.ShrinkFive

/-! # The remaining compact shrinker is Einstein and the flow has a slice alternative -/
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
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator

open Isotropic Isotropic.Deform Isotropic.Deform.Jacobi

namespace CompactShrink.Obstruction
variable {C : CompactShrink.{u} n} (h : C.Obstruction)
include h

theorem einstein (x : C.X) (v w : TangentSpace (𝓡 n) x) :
    ricciTensor C.g x v w = 1/2 * C.g.inner x v w := by
  have hd := h.high
  let : NeZero n := ⟨by omega⟩
  obtain ⟨y,u,z,hb,hz,_⟩ := h.null
  have hp : ParallelNull C.g := by
    intro γ hγ b hb
    exact shrinker_parallel_null C.soliton C.pic hγ hb
  have hr : AllNullRows C.g := fun _ _ _ => shrinker_null C.soliton C.pic
  have hn : ¬ StrictPIC2 C.g := fun ht => (ht y u z hb).ne' hz
  obtain ⟨c,hc⟩ := (Rows.einstein_or_kahler C.soliton.complete hp hr C.pic h.positive
    (by omega) hn).resolve_right fun ⟨K,hK⟩ => h.no_complex K hK
  have he (a : C.X) : metricScalarAt C.g a = n*c := by
    obtain ⟨E,hh⟩ := exists_orthonormal_basis C.g a
    rw [metricScalarAt_eq_sum_ricciTensor_orthonormal C.g E hh]
    simp only [hc,hh,ite_true,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      show Module.finrank ℝ (TangentSpace (𝓡 n) a) = n from finrank_euclideanSpace_fin,nsmul_eq_mul]
  exact C.einstein_of_constant (fun a b => (he a).trans (he b).symm) x v w

theorem potential (x : C.X) : C.ψ x = (n:ℝ)/2 :=
  C.potential_of_einstein h.einstein x

end CompactShrink.Obstruction

namespace RealLeaf.Obstruction
variable {P : RealLeaf.{u} n} (h : P.Obstruction)
include h

theorem early_alternative :
    (∀ t < (0:ℝ), StrictPIC2 (P.flow.S.metric t)) ∨
    ∃ b < (0:ℝ), ∀ t ≤ b,
      (∃ c : ℝ, ∀ (x : P.X) (v w : TangentSpace (𝓡 n) x),
        ricciTensor (P.flow.S.metric t) x v w = c * (P.flow.S.metric t).inner x v w) ∨
      ∃ J, IsKahler (P.flow.S.metric t) J := by
  have hd := h.dim
  let : NeZero n := ⟨by omega⟩
  let : CompactSpace P.X := h.compact
  by_cases hT : ∀ t < (0:ℝ), StrictPIC2 (P.flow.S.metric t)
  · exact Or.inl hT
  push Not at hT
  obtain ⟨a,ha,hna⟩ := hT
  obtain ⟨b,hb,hs⟩ := h.early_positive
  refine Or.inr ⟨min a b,(min_le_left a b).trans_lt ha,fun t ht => ?_⟩
  obtain ⟨hta,htb⟩ := le_min_iff.mp ht
  have ht' := hta.trans_lt ha
  obtain ⟨_,hn⟩ := h.nc
  have hn' := mt (strict_forward (realKappa_of_typeI P.pic P.typeI hn) hta ha) hna
  have hp : ParallelNull (P.flow.S.metric t) := by
    intro γ hγ c hc
    exact flow_parallel_null P.pic ht' hγ hc
  have hr : AllNullRows (P.flow.S.metric t) := fun _ _ _ => flow_null P.pic ht'
  exact Rows.einstein_or_kahler (P.flow.complete t ht'.le) hp hr (P.pic t ht'.le)
    (hs t htb).1 (by omega) hn'

end RealLeaf.Obstruction

end Paper
end AncientKRF
end
