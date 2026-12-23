import FullKRF.PicProjectionLine

/-! # A parallel reflection with prescribed Ricci-null axis -/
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

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
variable {γ : ℝ → M} {U V : ∀ t, TangentSpace (𝓡 n) (γ t)}
    {D : TangentReflection G}

open Product
variable [NeZero n] [ConnectedSpace M]
theorem line_reflects (hc : RiemannianMetricComplete G) (hp : ParallelNull G)
    (ha : ∀ z, NullAlgebra G z) {Y : SmoothField Iₙ M}
    (hY : ParallelField G Y) (hx : OntoLine G (x := x) P (Y x)) :
    ∃ L : ∀ y : M, TangentSpace Iₙ y →L[ℝ] TangentSpace Iₙ y,
      Reflects G (mirror G L) ∧ L x = P := by
  have he (y : M) : ∃ A : TangentSpace Iₙ y →L[ℝ] TangentSpace Iₙ y,
      OntoLine G (x := y) A (Y y) := by
    obtain ⟨B,hB,hb⟩ := line_between hc hp hY x y
    exact ⟨carry B P,by rw [← hb]; exact hx.transport hB⟩
  choose L hL using he
  refine ⟨L,⟨mirror_orthogonal (fun y => (hL y).1),fun y => Block.mirror_symm (hL y).1,
      fun y => Block.mirror_radial (hL y).1 (ha y),?_⟩,(hL x).unique hx⟩
  intro γ hγ b hb A u
  have hh := (hL (γ 0)).transport (hp hγ hb)
  rw [parallel_field_move hY hγ hb] at hh
  have heq := (hL (γ b)).unique hh
  rw [mirror_apply,mirror_apply,heq,carry_action,map_sub,map_smul]

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem kernel_projector (hp : PIC2 (paperRm G x)) {v : Tx}
    (hv : v ∈ (ricciSharp G x).ker) : ∃ P : EndX, OntoLine G (x := x) P v := by
  let W := Submodule.span ℝ ({v} : Set Tx)
  have hk (a b : Tx) : operator G x a b v = 0 := by
    apply inner_ext_at G x
    intro w
    have h := hp.rm_zero_of_ricci_zero x ((mem_kernel_iff hp v).mp hv) w a b
    rw [(Eternal.algebraic G x).pair_swap,paperRm,eq_inner_riem,neg_eq_zero] at h
    rw [G.symm x _ w,G.symm x 0 w,map_zero]
    exact h
  have hi : ∀ a b, ∀ ⦃z⦄, z ∈ W → operator G x a b z ∈ W := by
    intro a b z hz
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul,hk,smul_zero]
    exact W.zero_mem
  obtain ⟨P,hP,he⟩ := block_of_invariant hi
  exact ⟨P,hP,fun w => (he w).trans Submodule.mem_span_singleton⟩

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
