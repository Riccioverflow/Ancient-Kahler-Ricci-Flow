import FullKRF.PicBarrierSupport
import FullKRF.PicTime
import KRFRank.ParabolicContact

/-! # The time derivative at an interior maximum in a moving orthonormal gauge -/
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

theorem move_read (A : TF₁) (P : PastGauge F.S) (ht : t < 0) (w : Tx) :
    HasDerivAt (fun s => readOne A x (move P t s w))
      (readOne A x (ricciSharp (gₜ) x w)) t :=
  (readOne A x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (move_deriv P ht w)

theorem test_time (P : PastGauge F.S) (ht : t < 0) (B : Quad) (f : Fn) (u v : Cx) :
    HasDerivAt (fun s => test (F.S.metric s) B f (travel P t s u) (travel P t s v))
      (vertical (gₜ) B u v) t := by
  have h := (((move_read (B 0) P ht u.1).add (move_read (B 1) P ht u.2)).add
    (move_read (B 2) P ht v.1)).add (move_read (B 3) P ht v.2)
  apply ((h.sub_const (mag (gₜ) u + mag (gₜ) v)).sub_const (f x)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ht] with s hs
  rw [test,travel_mag P ht.le hs.le,travel_mag P ht.le hs.le]
  rfl

def High (F : AncientFlow Iₙ M) (B : Quad) (f : Fn) (u v : Cx) (N C r t : ℝ) :=
  peak N C r t (sec (F.S.metric t) u v) (test (F.S.metric t) B f u v)

theorem time (ht : t < 0)
    (hh : ∀ᶠ s in 𝓝 t, ∀ p q : Cx, High F B f p q N C r s ≤ High F B f u v N C r t) :
    let δ := (N^2)⁻¹ * TwoPlanes.slope (N^2) (C+N*(t-r)^2) (test (gₜ) B f u v)
    value (roughLap0SField (gₜ) (metricRm04 (gₜ)) x) u v -
      2 * value (curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x) u v +
      δ * (vertical (gₜ) B u v - 2*N*(t-r)) = 0 := by
  obtain ⟨P⟩ := F.past_gauge
  have h₁ := test_time P ht B f u v
  have h₂ := ((((hasDerivAt_id' t).sub_const r).pow 2).const_mul N).const_add C
  have h₃ := (((h₁.sub h₂).const_mul (N^2)).exp).const_mul ((N^2)⁻¹)
  have hd := (value_time P ht u v).add h₃
  have hm : IsLocalMax (fun s => High F B f (travel P t s u) (travel P t s v) N C r s) t := by
    filter_upwards [hh] with s hs
    simp only [travel_self]
    exact hs _ _
  simp only [High,peak,← value_rm,boost] at hm
  have he := hm.hasDerivAt_eq_zero hd
  dsimp only [TwoPlanes.slope,boost]
  norm_num [Pi.sub_apply,Pi.pow_apply,travel_self] at he
  linarith only [he]

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
