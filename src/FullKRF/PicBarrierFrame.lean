import FullKRF.PicBarrierForm
import FullKRF.PicBarrierOne
import KRFRank.FrameTransport

/-! # Stationarity of entries for parallel pairs and normal tests -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
    {P Q U V Z : ∀ r, TangentSpace (𝓡 n) (γ r)}

omit [SigmaCompactSpace M] in
theorem normal_entry (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hz : Stationary G γ Z s)
    (hn : Normal G B (γ s)) (i : Fin 4) :
    HasDerivAt (fun r => readOne (B i) (γ r) (Z r)) 0 s := by
  let w := mfderiv Iᵣ Iₙ γ s (1:ℝ)
  have he : vec2 (I := Iₙ) w (Z s) = Fin.cons w (fun _ => Z s) := by
    funext j; fin_cases j <;> rfl
  rw [← hn i w (Z s),he]
  exact stationary_derivative (B i) hγ (fun _ => Z) (fun _ => hz)

omit [SigmaCompactSpace M] [T2Space M] in
theorem parallel_weight (hγ : ContMDiff Iᵣ Iₙ ∞ γ)
    (hP : ∀ r ∈ Icc 0 b, Stationary G γ P r)
    (hQ : ∀ r ∈ Icc 0 b, Stationary G γ Q r) (hs : s ∈ Icc 0 b) :
    mag G (x := γ s) (P s,Q s) = mag G (x := γ 0) (P 0,Q 0) := by
  exact congrArg₂ (· + ·) (Stationary.inner_const hγ hP hP s hs)
    (Stationary.inner_const hγ hQ hQ s hs)

omit [SigmaCompactSpace M] [T2Space M] in
theorem parallel_entry (hγ : ContMDiff Iᵣ Iₙ ∞ γ)
    (hP : ∀ r ∈ Icc 0 b, Stationary G γ P r)
    (hQ : ∀ r ∈ Icc 0 b, Stationary G γ Q r)
    (hU : ∀ r ∈ Icc 0 b, Stationary G γ U r)
    (hV : ∀ r ∈ Icc 0 b, Stationary G γ V r)
    (A : ℝ → (Quad))
    (ha : ∀ r, Represents G (A r) (x := γ r) (P r,Q r) (U r,V r))
    (hZ : ∀ r ∈ Icc 0 b, Stationary G γ Z r) (i : Fin 4)
    (hs : s ∈ Icc 0 b) :
    readOne (A s i) (γ s) (Z s) = readOne (A 0 i) (γ 0) (Z 0) := by
  let W := fun r => parts (x := γ r) (P r,Q r) (U r,V r) i
  have hw (r) (hr : r ∈ Icc 0 b) : Stationary G γ W r := by
    unfold W
    fin_cases i
    · exact hP r hr
    · exact hQ r hr
    · exact hU r hr
    · exact hV r hr
  rw [ha,ha]
  exact congrArg (fun f : ℝ => 2*f) (Stationary.inner_const hγ hw hZ s hs)

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
