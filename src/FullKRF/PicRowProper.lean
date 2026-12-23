import FullKRF.PicRowAgree
import FullKRF.PicRowSystem
import FullKRF.PicTwist
import FullKRF.AxisNormal

/-! # A parallel complex null plane excludes the full rotation algebra -/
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
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open RicciIdentity.Tensor0S
variable {k : ℕ}
    {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) (k+2)}
    {r : Fin k → TangentSpace (𝓡 n) x}
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞)

namespace Rows


open ComplexStructure
variable [NeZero n] [CompactSpace M]

theorem proper (hp : ParallelNull G) (hr : AllNullRows G) (hs : Positive (paperRm G x))
    (hb : Balanced G u v) (hz : sec G u v = 0) :
    ¬ ∀ a b : Tx, rotation G a b ∈ algebra G x := by
  intro h
  have hi := (injective_iff_map_eq_zero _).mp
    (hb.injective hs ((paired_iff hs.alg).mpr (hr x u v hz)))
  have hn : u.1 ≠ 0 := by
    intro he
    have hh := hi ![1,0,0,0] (by simp [realPart_eval,he])
    exact one_ne_zero (congrFun hh 0)
  let z : Four := ![-G.inner x u.1 v.1,-G.inner x u.1 v.2,G.inner x u.1 u.1,G.inner x u.1 u.2]
  have he : realPart u v z = 0 := by
    apply FormPower.metric_test G
    intro b
    have hh := on_null hp hr hz (f := fun a w => G.inner x w (rotation G u.1 b a))
      (h u.1 b).1
    rw [G.symm x _ b,G.symm x 0 b,map_zero,realPart_eval]
    change G.inner x b (-G.inner x u.1 v.1 • u.1 + (- -G.inner x u.1 v.2) • u.2 +
      G.inner x u.1 u.1 • v.1 + (-G.inner x u.1 u.2) • v.2) = 0
    change G.inner x v.1 (G.inner x u.1 u.1 • b - G.inner x b u.1 • u.1) =
      G.inner x v.2 (G.inner x u.1 u.2 • b - G.inner x b u.2 • u.1) at hh
    simp only [map_sub,map_smul,smul_eq_mul,G.symm x v.1 b,G.symm x v.2 b,
      G.symm x v.1 u.1,G.symm x v.2 u.1] at hh
    simp only [map_add,map_smul,smul_eq_mul]
    linarith only [hh]
  exact (G.pos x _ hn).ne' (congrFun (hi z he) 2)

end Rows

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
