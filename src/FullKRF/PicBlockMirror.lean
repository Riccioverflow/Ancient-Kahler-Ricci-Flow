import FullKRF.PicBlockCommute
import KRFRank.TangentReflection

/-! # The reflection in a zero-plane projection intertwines every Jacobi operator -/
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

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

omit [SigmaCompactSpace M]
def mirror (G : SmoothRiemannianMetric Iₙ M)
    (L : ∀ y : M, TangentSpace Iₙ y →L[ℝ] TangentSpace Iₙ y) : TangentReflection G :=
  ⟨fun y => (2:ℝ) • L y - ContinuousLinearMap.id ℝ _⟩

omit [T2Space M] in
theorem mirror_apply (G : SmoothRiemannianMetric Iₙ M)
    (L : ∀ y : M, TangentSpace Iₙ y →L[ℝ] TangentSpace Iₙ y) (v : Tx) :
    (mirror G L).reflect x v = (2:ℝ) • L x v - v := rfl

variable (hp : Block G (x := x) (L x))
include hp

omit [T2Space M] in
theorem Block.mirror_twice (u : Tx) :
    (mirror G L).reflect x ((mirror G L).reflect x u) = u := by
  rw [mirror_apply,mirror_apply,map_sub,map_smul,hp.idem]
  module

omit [T2Space M] in
theorem Block.mirror_symm (u v : Tx) :
    G.inner x ((mirror G L).reflect x u) v = G.inner x u ((mirror G L).reflect x v) := by
  simp only [mirror_apply,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hp.symm]

omit [T2Space M] in
theorem Block.mirror_iso (u v : Tx) :
    G.inner x ((mirror G L).reflect x u) ((mirror G L).reflect x v) = G.inner x u v := by
  rw [Block.mirror_symm hp,Block.mirror_twice hp]

theorem Block.mirror_radial (h : NullAlgebra G x) (u v w : Tx) :
    G.inner x u (riemannOp (leviCivitaConnection G) x w v v) =
    G.inner x ((mirror G L).reflect x u)
      (riemannOp (leviCivitaConnection G) x ((mirror G L).reflect x w) v v) := by
  rw [← eq_inner_riem,← eq_inner_riem]
  apply neg_injective
  change paperRm G x w v v u =
    paperRm G x ((mirror G L).reflect x w) v v ((mirror G L).reflect x u)
  have ha := Eternal.algebraic G x
  have h₁ := (hp.slots h).1
  have h₂ := (hp.slots h).2
  have he (p q : Tx) : paperRm G x ((mirror G L).reflect x p) v v q =
      paperRm G x p v v ((mirror G L).reflect x q) := by
    have hx (a : Tx) : paperRm G x ((mirror G L).reflect x a) v v q =
        2 * paperRm G x (L x a) v v q - paperRm G x a v v q := by
      rw [mirror_apply,sub_eq_add_neg,ha.add_left,ha.smul_left,neg₁ ha,sub_eq_add_neg]
    rw [hx,h₂,ha.pair_swap p v (L x v),h₁,ha.anti_first v (L x q),
      ha.pair_swap p v v,ha.anti_first v q,
      ha.pair_swap p v v,ha.anti_first v ((mirror G L).reflect x q),
      mirror_apply,sub_eq_add_neg ((2:ℝ) • L x q) q,ha.add_left,ha.smul_left,neg₁ ha]
    ring
  rw [he,Block.mirror_twice hp]

omit hp [T2Space M] in
theorem mirror_orthogonal (hl : ∀ y, Block G (x := y) (L y)) :
    (mirror G L).Orthogonal := by
  refine ⟨fun y v => Block.mirror_twice (hl y) v,?_⟩
  intro y u v c d hcd hu hv
  have he := Block.mirror_iso (hl y) u v
  rw [hu,hv,map_smul (G.inner y),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,hcd] at he
  linarith

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
