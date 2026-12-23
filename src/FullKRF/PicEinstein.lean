import FullKRF.PicAdvance
import DifferentialGeometry.Geometry.Curvature.Einstein

/-! # Trace rigidity and Schur's lemma at the limiting parameter -/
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

omit [SigmaCompactSpace M]
variable [NeZero n]

theorem floor.spectrum (hr : floor G (1/n)) {E : Module.Basis (Fin rnk) ℝ Tx}
    {l : Fin rnk → ℝ} (he : ∀ i j, G.inner x (E i) (E j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (E i) = l i • E i) (hs : ∑ i, l i = metricScalarAt G x) :
    l = fun _ => metricScalarAt G x / n := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hh (i) : 0 ≤ l i - metricScalarAt G x / n := by
    apply sub_nonneg.mpr
    simpa only [div_mul_eq_mul_div,one_mul] using eigen_floor hr he hl i
  have hz : ∑ i, (l i - metricScalarAt G x / n) = 0 := by
    rw [Finset.sum_sub_distrib,hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      finrank_euclideanSpace_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn,sub_self]
  funext i
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hh j)).mp hz i
    (Finset.mem_univ _))

theorem floor.einstein (hr : floor G (1/n)) (hn : RealPropagation.RicNonneg G x)
    (v w : Tx) : ricciTensor G x v w = (metricScalarAt G x / n) * G.inner x v w := by
  obtain ⟨E,l,he,hl,_,hs⟩ := hn.eigenframe
  have hh := hr.spectrum he hl hs
  let a i := G.inner x (E i) v
  let b i := G.inner x (E i) w
  have hv : ∑ i, a i • E i = v := orth_coordinates E he v
  have hw : ∑ i, b i • E i = w := orth_coordinates E he w
  rw [← hv,← hw,inner_sum he,ric_sum he hl,hh,Finset.mul_sum]
  simp only [mul_assoc]

theorem floor.constant [ConnectedSpace M] (hr : floor G (1/n))
    (hn : ∀ y, RealPropagation.RicNonneg G y) (hd : n ≠ 2) :
    ∃ R : ℝ, ∀ y, metricScalarAt G y = R := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  apply metricScalar_eq_const_of_einstein G (by rwa [finrank_euclideanSpace_fin])
  intro y z w
  rw [metricRicciAt_apply_eq_ricciTensor,finrank_euclideanSpace_fin]
  exact hr.einstein (hn y) z w

end Deform

end Isotropic

end Paper
end AncientKRF
end
