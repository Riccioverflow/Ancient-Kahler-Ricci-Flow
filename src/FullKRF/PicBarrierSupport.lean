import FullKRF.PicBarrierTest
import FullKRF.PicPenaltyBound

/-! # The curvature reaction at a maximum of an exponential test -/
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

def Touch (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (f : Fn) (u v : Cx)
    (ε K b : ℝ) : Prop :=
  ∀ y : M, ∀ p q : TangentSpace Iₙ y × TangentSpace Iₙ y,
    -sec G p q + ε * boost K b (test G B f p q) ≤
      -sec G u v + ε * boost K b (test G B f u v)

omit [SigmaCompactSpace M] [T2Space M] in
theorem Touch.bound (h : Touch G B f u v ε K b) (hε : 0 ≤ ε) :
    VerticalBound G u v (ε * slope K b (test G B f u v)) := by
  have hs (p q : Cx) :
      sec G u v + ε * slope K b (test G B f u v) * (test G B f p q - test G B f u v)
        ≤ sec G p q := by
    linarith only [h x p q,mul_le_mul_of_nonneg_left
      (boost_support K (test G B f u v) (test G B f p q) b) hε]
  intro p q
  have he := congrArg (fun a => ε * slope K b (test G B f u v) * a) (test_second G B f u v p q)
  linarith only [he,hs (u+p) (v+q),hs (u-p) (v-q)]

omit [SigmaCompactSpace M] in
theorem Touch.estimate (h : Touch G B f u v ε K b) (hε : 0 ≤ ε)
    (hd : 0 ≤ ε * slope K b (test G B f u v)) (hs : ε * slope K b (test G B f u v) ≤ 1) :
    -2 * (ε * slope K b (test G B f u v)) * (rho G u + rho G v + n) ≤
      2 * value (curvatureQuadraticCombination G (metricRm04 G) x) u v := by
  refine le_trans ?_ (h.bound hε).reaction
  apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hd)
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) hs) _

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
