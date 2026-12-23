import FullKRF.PicComparisonParallel
import FullKRF.ParallelFour

/-! # The comparison field is fixed by the full transported curvature action -/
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

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

theorem Coherent.fixed [CompactSpace M] [NeZero n] (hd : Coherent G D) (hp : ParallelNull G)
    (x : M) (a b : TangentSpace Iₙ x) : Fixes (D x) (operator G x a b) := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  exact fixes_of_parallel (x := x) (T := D x) (hd.parallel hp)
    (fun u v w z => hd.value hp x (vec4 u v w z)) a b

theorem Coherent.orbit_fixes [CompactSpace M] [NeZero n]
    (hd : Coherent G D) (hp : ParallelNull G) {T : Operator (TangentSpace Iₙ x)}
    (ht : T ∈ orbitAt G x) (a b : Tx) : Fixes (D x) (T a b) := by
  obtain ⟨y,A,hA,rfl⟩ := ht
  rw [← hd hA]
  exact back_fixes (hd.fixed hp y (A a) (A b)) A

theorem Coherent.invariant [CompactSpace M] [NeZero n]
    (hd : Coherent G D) (hp : ParallelNull G)
    (hm : operator G x - D x ∈ directions (orbitAt G x)) : Invariant (D x) := by
  have h (T : Operator Tx) (ht : T ∈ Submodule.span ℝ (orbitAt G x)) (a b : Tx) :
      Fixes (D x) (T a b) := by
    refine Submodule.span_induction (p := fun R _ => Fixes (D x) (R a b)) ?_ ?_ ?_ ?_ ht
    · exact fun _ hy => hd.orbit_fixes hp hy a b
    · intro u v
      simp
    · intro R T _ _ hR hT u v
      simp only [LinearMap.add_apply,add_mul,mul_add,map_add]
      rw [add_sub_add_comm,hR u v,hT u v]
      abel
    intro r R _ hR u v
    simp only [LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,map_smul,
      ← smul_sub,hR u v,smul_add]
  exact h _ (mem_span hm)

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
