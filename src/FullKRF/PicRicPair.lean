import FullKRF.PicRotationTrace

/-! # Ricci nullity from vanishing infinitesimal variations of a balanced complex plane -/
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

namespace Jacobi
omit [SigmaCompactSpace M]

def NullRows (G : SmoothRiemannianMetric Iₙ M) (x : M) :=
  ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x, sec G u v = 0 →
    ∀ a b, extendCurvature (paperRm G x) (starVec u) (starVec v) a b = 0

theorem NullRows.parts (h : NullRows G x) (hz : sec G u v = 0) (z w : Tx) :
    paperRm G x u.1 v.1 z w + paperRm G x v.2 u.2 z w = 0 ∧
    paperRm G x u.1 v.2 z w + paperRm G x u.2 v.1 z w = 0 := by
  have ha := Eternal.algebraic G x
  have he := h _ _ hz (z,0) (w,0)
  rw [first_pair ha] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [extendPair,starVec,neg₁ ha,neg₂ ha] at hr hi
  rw [ha.anti_first v.2]
  constructor <;> linarith

def ricPair (G : SmoothRiemannianMetric Iₙ M) (a b z w : Tx) :=
  G.inner x z a * ricciTensor G x b w - G.inner x z b * ricciTensor G x a w

theorem ric_cancel {a b c d : TangentSpace Iₙ x}
    (hz : ∀ z w, paperRm G x a b z w + paperRm G x c d z w = 0)
    (hv : ∀ i z w y, variation G (rotation G i z) a b w y +
      variation G (rotation G i z) c d w y = 0) (z w : Tx) :
    ricPair G a b z w + ricPair G c d z w = 0 := by
  obtain ⟨E,he⟩ := exists_orthonormal_basis G x
  have h := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => hv (E i) z w (E i))
  rw [Finset.sum_add_distrib] at h
  have hh := (congrArg₂ (· + ·) (trace_variation he a b z w)
    (trace_variation he c d z w)).symm.trans h
  unfold ricPair
  linarith only [hh,hz w z]

theorem ric_from_pairs (hu : Balanced G u v)
    (h₁ : ∀ z w, ricPair G u.1 v.1 z w + ricPair G v.2 u.2 z w = 0)
    (h₂ : ∀ z w, ricPair G u.1 v.2 z w + ricPair G u.2 v.1 z w = 0)
    (w : Tx) : ricciTensor G x v.1 w = 0 ∧ ricciTensor G x v.2 w = 0 := by
  have hr := congrArg Complex.re hu.perp
  have hi := congrArg Complex.im hu.perp
  have hn := hu.first
  simp only [bil,starVec,map_neg,neg_apply,sub_neg_eq_add,Complex.zero_re,Complex.zero_im] at hr hi
  unfold mag at hn
  unfold ricPair at h₁ h₂
  constructor
  · linear_combination h₁ u.1 w + h₂ u.2 w - ricciTensor G x v.1 w * hn +
      ricciTensor G x u.1 w * hr - ricciTensor G x u.2 w * hi +
      ricciTensor G x v.2 w * G.symm x u.1 u.2
  · linear_combination h₂ u.1 w - h₁ u.2 w - ricciTensor G x v.2 w * hn +
      ricciTensor G x u.1 w * hi + ricciTensor G x u.2 w * hr +
      ricciTensor G x v.1 w * G.symm x u.2 u.1

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
