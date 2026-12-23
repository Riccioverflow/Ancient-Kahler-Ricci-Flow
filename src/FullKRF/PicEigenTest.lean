import FullKRF.PicDeform
import FullKRF.RealRicci
import FullKRF.RicNonneg

/-! # The lower Ricci test at an eigenvector -/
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

def floor (G : SmoothRiemannianMetric Iₙ M) (r : ℝ) :=
  ∀ x : M, ∀ a : TangentSpace Iₙ x,
    r * metricScalarAt G x * G.inner x a a ≤ ricciTensor G x a a

variable {l : Fin d → ℝ} {r : ℝ}

theorem eigen_floor (h : floor G r)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (e i) = l i • e i) (i) :
    r * metricScalarAt G x ≤ l i := by
  simpa only [eigen_ric he hl,he,ite_true,mul_one] using h x (e i)

theorem of_eigen_floor (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (e i) = l i • e i)
    (h : ∀ i, r * metricScalarAt G x ≤ l i) (a : Tx) :
    r * metricScalarAt G x * G.inner x a a ≤ ricciTensor G x a a := by
  have hh := orth_coordinates e he a
  let q := fun i => G.inner x (e i) a
  have hm : ∑ i, q i • e i = a := hh
  refine (congrArg (fun v => r * metricScalarAt G x * G.inner x v v) hm).symm.trans_le
    (le_trans ?_ (congrArg (fun v => ricciTensor G x v v) hm).le)
  rw [inner_sum he,ric_sum he hl,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc (l i)]
  exact mul_le_mul_of_nonneg_right (h i) (mul_self_nonneg _)

theorem component (G : SmoothRiemannianMetric Iₙ M) (e : Module.Basis (Fin d) ℝ Tx)
    (i j : Fin d) :
    (coordinates G e).sec (unit i) (unit j) = paperRm G x (e i) (e j) (e i) (e j) := by
  rw [← sec_lift,lift_unit,lift_unit]
  have h := Eternal.algebraic G x
  simp [sec,extendCurvature,extendPair,starVec,zero₁ h,zero₂ h,zero₃ h,zero₄ h]

theorem improve_eigen {E : Module.Basis (Fin rnk) ℝ Tx} {ls : Fin rnk → ℝ}
    (he : ∀ i j, G.inner x (E i) (E j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib G x (E i) = ls i • E i) (hT : tr ls = metricScalarAt G x)
    (hs : (n:ℝ)*s < 1) (ht : 0 < metricScalarAt G x)
    (hp : Holds G s) (hr : floor G r) (i : Fin rnk) (hz : ls i = r * metricScalarAt G x)
    (hq : curvatureRicciContractionAt G x (vec2 (E i) (E i)) ≤
      r * normSq0S G x 2 (metricRicciAt G x)) : s ≤ r := by
  rw [contraction_in_eigenframe G x E ls he hl,norm_eigen he hl] at hq
  apply ricci_floor (i := i) (ric_coordinates he hl) (positive he hl hT hp)
  · rwa [Fintype.card_fin,finrank_euclideanSpace_fin]
  · rwa [hT]
  · rw [hT]
    exact eigen_floor hr he hl
  · rwa [hT]
  simpa only [component] using hq

end Deform

end Isotropic

end Paper
end AncientKRF
end
