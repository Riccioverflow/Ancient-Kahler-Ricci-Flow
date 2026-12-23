import FullKRF.PicGeometry
import FullKRF.ConePlanes
import FullKRF.ConeBianchi
import FullKRF.ConeFloor
import KRFSplitting.Reaction
import KRFRank.RicciComponents

/-! # Real and complex traces in a Ricci eigenframe -/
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
omit [SigmaCompactSpace M]

variable {l : Fin d → ℝ}

theorem eigen_ric (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (e i) = l i • e i) (i j) :
    ricciTensor G x (e i) (e j) = if i = j then l i else 0 := by
  rw [← inner_ricEndoRaisedFib,hl,map_smul,smul_apply,he,smul_eq_mul,mul_ite,mul_one,mul_zero]

theorem norm_eigen (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (e i) = l i • e i) :
    normSq0S G x 2 (metricRicciAt G x) = tr (l^2) := by
  rw [ricci_components (f := e) he]
  simp [eigen_ric he hl,tr,ite_pow]

theorem ric_sum (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (e i) = l i • e i) (a b : Fin d → ℝ) :
    ricciTensor G x (∑ i, a i • e i) (∑ i, b i • e i) =
      ∑ i, l i * a i * b i := by
  simp [map_sum,eigen_ric he hl,smul_eq_mul,mul_comm,mul_left_comm]

theorem real_trace {E : Module.Basis (Fin rnk) ℝ Tx}
    (he : ∀ i j, G.inner x (E i) (E j) = if i = j then 1 else 0) (a b : Tx) :
    ∑ i, paperRm G x a (E i) b (E i) = ricciTensor G x a b := by
  rw [ricciTensor_eq_orthonormal_trace G x a b E he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (Eternal.algebraic G x).anti_first a (E i) b (E i)
  rw [h,paperRm,neg_neg,eq_inner_riem]
  exact G.symm x _ _

theorem ric_coordinates {E : Module.Basis (Fin rnk) ℝ Tx} {ls : Fin rnk → ℝ}
    (he : ∀ i j, G.inner x (E i) (E j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (E i) = ls i • E i) :
    ric (coordinates G E) = diag ls := by
  funext z w
  have hh (v u : Tx) : ∑ i, paperRm G x v (E i) u (E i) = ricciTensor G x v u :=
    real_trace he v u
  apply Complex.ext <;>
    simp only [ric,coordinates,frame_cross,interlace,extendPair,
      Complex.re_sum,Complex.im_sum,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.I_re,Complex.I_im,one_mul,Complex.ofReal_re,Complex.ofReal_im,zero_add,
      sub_zero,add_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,hh,
      lift,ric_sum he hl,diag,act,dotProduct,Complex.mul_re,Complex.mul_im,zero_mul,Finset.sum_const_zero]



end Isotropic

end Paper
end AncientKRF
end
