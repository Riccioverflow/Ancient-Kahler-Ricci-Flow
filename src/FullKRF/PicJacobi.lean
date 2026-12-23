import FullKRF.TangentOperator
import FullKRF.PicNullFrame

/-! # The Jacobi operators of a null real plane commute and satisfy a quadratic identity -/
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
omit [SigmaCompactSpace M]
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
local notation "Rₓ" => CurvatureTrace.operator G x
variable {A B : Module.End ℝ (TangentSpace (𝓡 n) x)}
namespace Jacobi

open Matrix
def block (G : SmoothRiemannianMetric Iₙ M) (a b : Tx) : Endₓ :=
  ((operator G x).flip a).flip b

theorem block_eval (G : SmoothRiemannianMetric Iₙ M) (a b c d : Tx) :
    G.inner x (block G a b c) d = paperRm G x a c b d := by
  rw [G.symm,paperRm,eq_inner_riem]
  change G.inner x d (operator G x c a b) = -G.inner x d (operator G x a c b)
  rw [anti G x c a,LinearMap.neg_apply,map_neg]

def entries (G : SmoothRiemannianMetric Iₙ M) (e : Module.Basis (Fin d) ℝ Tx)
    (A : Endₓ) : Matrix (Fin d) (Fin d) ℂ :=
  of fun i j => (G.inner x (A (e i)) (e j) : ℂ)

theorem entries_block (G : SmoothRiemannianMetric Iₙ M)
    (e : Module.Basis (Fin d) ℝ Tx) (a b : Tx) :
    entries G e (block G a b) = jacobiMatrix G e a b := by
  ext i j
  simp only [entries,jacobiMatrix,of_apply,block_eval]

omit [T2Space M] in
theorem entries_mul (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (A B : Endₓ) : entries G e (A * B) = entries G e B * entries G e A := by
  ext i j
  simp only [entries,of_apply,mul_apply_eq_comp,Matrix.mul_apply]
  conv_lhs => rw [← orth_coordinates e he (B (e i))]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Complex.ofReal_sum,
    Complex.ofReal_mul,G.symm x _ (B (e i))]

omit [T2Space M] in
theorem entries_injective (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) :
    Function.Injective (entries G e) := by
  intro A B h
  apply e.ext
  intro i
  have hh (j) : G.inner x (e j) (A (e i)) = G.inner x (e j) (B (e i)) := by
    rw [G.symm _ (e j),G.symm _ (e j)]
    exact Complex.ofReal_injective (congrArg (fun m => m i j) h)
  exact (orth_coordinates e he _).symm.trans (by
    simp only [hh]; exact orth_coordinates e he _)

theorem relations (hp : PIC2 (paperRm G x)) {a b : Tx}
    (hz : paperRm G x a b a b = 0)
    (hq : value (curvatureQuadraticCombination G (metricRm04 G) x) (a,0) (b,0) ≤ 0) :
    Commute (block G a a) (block G a b) ∧
    block G a a * block G b b = block G a b * block G a b := by
  obtain ⟨E,he⟩ := exists_orthonormal_basis G x
  obtain ⟨_,h₂,_,h₄⟩ := jacobi_relations hp hz hq he
  constructor
  · apply entries_injective he
    rw [entries_mul he,entries_mul he,entries_block,entries_block]
    exact h₂.symm
  apply entries_injective he
  rw [entries_mul he,entries_mul he,entries_block,entries_block,entries_block]
  exact h₄

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
