import FullKRF.PicNullLie

/-! # Contracting infinitesimal rotations in a curvature row by the first Bianchi identity -/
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
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
omit [SigmaCompactSpace M]

def variation (G : SmoothRiemannianMetric Iₙ M) (A : Endₓ) (a b w y : Tx) :=
  paperRm G x (A a) b w y + paperRm G x a (A b) w y

theorem last_slot {E : Module.Basis (Fin rnk) ℝ Tx}
    (he : ∀ i j, G.inner x (E i) (E j) = if i = j then 1 else 0) (a b w y : Tx) :
    ∑ i, G.inner x (E i) y * paperRm G x a b w (E i) = paperRm G x a b w y := by
  simp only [paperRm,eq_inner_riem]
  conv_rhs => rw [← orth_coordinates E he y]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,mul_neg,Finset.sum_neg_distrib]

theorem trace_first {E : Module.Basis (Fin rnk) ℝ Tx}
    (he : ∀ i j, G.inner x (E i) (E j) = if i = j then 1 else 0) (a b z w : Tx) :
    ∑ i, paperRm G x (rotation G (E i) z a) b w (E i) =
      paperRm G x z b w a + G.inner x z a * ricciTensor G x b w := by
  have h := Eternal.algebraic G x
  have hi (i) : paperRm G x (rotation G (E i) z a) b w (E i) =
      G.inner x (E i) a * paperRm G x z b w (E i) +
      G.inner x z a * paperRm G x b (E i) w (E i) := by
    change paperRm G x (G.inner x (E i) a • z - G.inner x z a • E i) b w (E i) = _
    rw [sub_eq_add_neg,← neg_smul,h.add_left,h.smul_left,h.smul_left,h.anti_first (E i) b]
    ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,last_slot he,real_trace he]

theorem trace_variation {E : Module.Basis (Fin rnk) ℝ Tx}
    (he : ∀ i j, G.inner x (E i) (E j) = if i = j then 1 else 0) (a b z w : Tx) :
    ∑ i, variation G (rotation G (E i) z) a b w (E i) =
      paperRm G x a b w z + G.inner x z a * ricciTensor G x b w -
        G.inner x z b * ricciTensor G x a w := by
  have h := Eternal.algebraic G x
  simp only [variation,h.anti_first a (rotation G _ z b),Finset.sum_add_distrib,
    Finset.sum_neg_distrib,trace_first he]
  have hh := h.bianchi z b a w
  rw [h.anti_last z b,h.anti_first b a,h.anti_last a b,h.anti_first a z,h.anti_last z a] at hh
  linarith only [hh]

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
