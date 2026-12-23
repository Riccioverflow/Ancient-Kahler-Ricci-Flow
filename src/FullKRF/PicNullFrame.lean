import FullKRF.ConeCommuting
import FullKRF.PicRealNull

/-! # The rank constraint and equality case of the Jacobi matrices in any orthonormal frame -/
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

open Matrix
omit [SigmaCompactSpace M]

theorem null_rank (hp : PIC2 (paperRm G x)) (hz : sec G u v = 0)
    (hq : value (curvatureQuadraticCombination G (metricRm04 G) x) u v ≤ 0)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    {z w : Vec (Fin d)} (h₁ : lift e z = u) (h₂ : lift e w = v) :
    ((coordinates G e).gram z w).rank ≤ d ∧
    (coordinates G e).gram z w * dual ((coordinates G e).gram z w) = 0 := by
  have hc : (coordinates G e).PositiveCone := by
    intro i j
    rw [← sec_lift]
    exact sec_nonneg hp _ _
  have h₀ : (coordinates G e).sec z w = 0 := by rw [← sec_lift,h₁,h₂,hz]
  have hr : (coordinates G e).reaction z w ≤ 0 := by
    rw [value_reaction he,h₁,h₂]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hq
  exact ⟨by simpa only [Fintype.card_fin] using Form.gram_rank hc h₀ hr,
    Form.gram_dual_zero hc h₀ hr⟩

def jacobiMatrix (G : SmoothRiemannianMetric Iₙ M)
    (e : Module.Basis (Fin d) ℝ Tx) (a b : Tx) : Matrix (Fin d) (Fin d) ℂ :=
  of fun i j => (paperRm G x a (e i) b (e j) : ℂ)

theorem jacobi_entry {z w : Vec (Fin d)} {a b : Tx}
    (h₁ : lift e z = (a,0)) (h₂ : lift e w = (b,0)) :
    (coordinates G e).jac z w = jacobiMatrix G e a b := by
  have ha := Eternal.algebraic G x
  ext i j
  simp only [Form.jac,coordinates,of_apply,frame_cross,h₁,h₂,jacobiMatrix]
  simp [interlace,extendPair,zero₁ ha,zero₃ ha]

omit [T2Space M] in
theorem lift_real (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (a : Tx) : ∃ z : Vec (Fin d), lift e z = (a,0) ∧ star z = z := by
  exact ⟨fun i => (G.inner x (e i) a : ℂ),by simp [lift,orth_coordinates e he],
    by funext i; simp⟩

theorem jacobi_relations (hp : PIC2 (paperRm G x)) {a b : Tx}
    (hz : paperRm G x a b a b = 0)
    (hq : value (curvatureQuadraticCombination G (metricRm04 G) x) (a,0) (b,0) ≤ 0)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) :
    let A := jacobiMatrix G e a a
    let B := jacobiMatrix G e a b
    let C := jacobiMatrix G e b b
    A*C = B*B ∧ A*B = B*A ∧ B*C = C*B ∧ C*A = B*B := by
  obtain ⟨z,h₁,hs⟩ := lift_real he a
  obtain ⟨w,h₂,ht⟩ := lift_real he b
  have hc : (coordinates G e).PositiveCone := by
    intro i j
    rw [← sec_lift]
    exact sec_nonneg hp _ _
  have h₀ : (coordinates G e).sec z w = 0 := by rw [← sec_lift,h₁,h₂,real_sec,hz]
  have hr : (coordinates G e).reaction z w ≤ 0 := by
    rw [value_reaction he,h₁,h₂]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hq
  have hh := Form.jac_relations hc (frame_bianchi e (Eternal.algebraic G x)) hs ht h₀ hr
  simpa only [jacobi_entry h₁ h₁,jacobi_entry h₁ h₂,jacobi_entry h₂ h₂] using hh

end Deform

end Isotropic

end Paper
end AncientKRF
end
