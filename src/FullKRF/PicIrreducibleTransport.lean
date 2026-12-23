import FullKRF.PicIrreducible
import FullKRF.PicNullEverywhere
import KRFRank.NullBlock

/-! # The null cone determines the invariant subspaces of curvature -/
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

open CurvatureTrace
namespace Jacobi
variable {y : M}
omit [SigmaCompactSpace M]

theorem transfer_space (hx : NullAlgebra G x) {A : Tx ≃ₗ[ℝ] TangentSpace Iₙ y}
    (ha : PreservesZero G A) (E : Submodule ℝ (TangentSpace Iₙ y))
    (hE : ∀ a b, ∀ ⦃z⦄, z ∈ E → operator G y a b z ∈ E)
    (p q : Tx) {u : Tx} (hu : A u ∈ E) :
    A (operator G x p q u) ∈ E := by
  obtain ⟨P,hP⟩ := exists_projector G E
  let v := operator G x p q u
  let w := A v - P (A v)
  let z := A.symm w
  have hw (r) (hr : r ∈ E) : G.inner y w r = 0 := by
    unfold w
    rw [map_sub,sub_apply,(hP _).2 r hr,sub_self]
  have hz : paperRm G x u z u z = 0 := by
    apply (ha.real u z).mp
    rw [show A z = w from A.apply_symm_apply _,paperRm,eq_inner_riem]
    exact neg_eq_zero.mpr (hw _ (hE _ _ hu))
  have ht := (hx u z hz).row p q
  rw [(Eternal.algebraic G x).pair_swap,paperRm,eq_inner_riem,neg_eq_zero] at ht
  have he : G.inner y w (A v) = 0 := by
    rw [show w = A z from (A.apply_symm_apply _).symm,ha.metric]
    exact ht
  have hh : w = 0 := by
    by_contra hn
    have hh := G.pos y w hn
    have hw' : G.inner y w (A v - P (A v)) = 0 := by
      rw [map_sub,he,hw _ (hP _).1,sub_zero]
    exact hh.ne' hw'
  change A v ∈ E
  rw [sub_eq_zero.mp (show A v - P (A v) = 0 from hh)]
  exact (hP _).1

theorem IrreducibleAt.transfer (hi : IrreducibleAt G x)
    (hx : NullAlgebra G x) {A : Tx ≃ₗ[ℝ] TangentSpace Iₙ y}
    (ha : PreservesZero G A) : IrreducibleAt G y := by
  intro E hE z hz hn w
  let U := E.comap A.toLinearMap
  have he : A.symm z ∈ U := show A (A.symm z) ∈ E by rwa [A.apply_symm_apply]
  have hh : A.symm z ≠ 0 := fun h => hn (A.symm.injective (h.trans (map_zero _).symm))
  have hv := hi U (fun p q _ hu => transfer_space hx ha E hE p q hu) he hh (A.symm w)
  change A (A.symm w) ∈ E at hv
  rwa [A.apply_symm_apply] at hv

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
