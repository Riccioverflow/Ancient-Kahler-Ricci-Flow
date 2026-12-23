import FullKRF.PicBarrierContinuity
import KRFRank.MixedFunctional

/-! # Controlling horizontal derivatives by finitely many coordinate fields -/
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

open Harnack
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

def differential (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (u v : Cx) : Tx →ₗ[ℝ] ℝ :=
  (formAt (metricNabla0S G (B 0)) x).flip u.1 + (formAt (metricNabla0S G (B 1)) x).flip u.2 +
    (formAt (metricNabla0S G (B 2)) x).flip v.1 + (formAt (metricNabla0S G (B 3)) x).flip v.2

def Normal (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (x : M) :=
  ∀ i : Fin 4, ∀ w u : TangentSpace Iₙ x, metricNabla0S G (B i) x (vec2 w u) = 0

omit [SigmaCompactSpace M] in
theorem differential_apply (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (u v : Cx) (w : Tx) :
    differential G B u v w = metricNabla0S G (B 0) x (vec2 w u.1) +
      metricNabla0S G (B 1) x (vec2 w u.2) + metricNabla0S G (B 2) x (vec2 w v.1) +
      metricNabla0S G (B 3) x (vec2 w v.2) := rfl

omit [SigmaCompactSpace M] in
theorem Normal.zero (h : Normal G B x) (u v : Cx) (w : Tx) : differential G B u v w = 0 := by
  rw [differential_apply,h,h,h,h]; ring

def coeff (i : Fin rnk) := ‖((Module.finBasis ℝ Eₙ).coord i).toContinuousLinearMap‖

def entries (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (X : Fin rnk → SmoothField Iₙ M)
    (u v : Cx) := ∑ i, coeff i * |differential G B u v (X i x)|

omit [SigmaCompactSpace M] in
theorem chart_bound (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (x : M)
    {y : M} (u v : TangentSpace Iₙ y × TangentSpace Iₙ y) (w : Eₙ)
    (X : Fin rnk → SmoothField Iₙ M)
    (hX : ∀ i, X i y = tangentConstInChart (I := Iₙ) x ((Module.finBasis ℝ Eₙ) i) y) :
    |differential G B u v (tangentConstInChart (I := Iₙ) x w y)| ≤ entries G B X u v * ‖w‖ := by
  let e := Module.finBasis ℝ Eₙ
  let T := (trivializationAt Eₙ (TangentSpace Iₙ : M → Type _) x).symmL ℝ y
  change |differential G B u v (T w)| ≤ _
  conv_lhs => rw [← e.sum_repr w]
  rw [map_sum,map_sum,entries,Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  have hc : |e.repr w i| ≤ coeff i * ‖w‖ := (e.coord i).toContinuousLinearMap.le_opNorm w
  rw [map_smul,map_smul,smul_eq_mul,abs_mul,hX]
  refine le_trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) ?_
  change coeff i * ‖w‖ * |differential G B u v (T (e i))| ≤
    coeff i * |differential G B u v (T (e i))| * ‖w‖
  exact le_of_eq (mul_right_comm _ _ _)

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
