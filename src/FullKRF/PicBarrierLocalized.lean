import FullKRF.PicBarrierContact
import FullKRF.PicBarrierEntries
import FullKRF.PicBarrierBest
import KRFRank.LocalCone

/-! # Localized contact on the null set and the chart distance penalty -/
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

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
variable [NeZero n]

theorem supported_contact (h : WeakPIC2 F) (ht : t < 0) (hz : sec (gₜ) u v = 0)
    (hB : Supported B) (hf : ∀ y, 0 ≤ f y) (hp : 0 ≤ score (gₜ) B u v - f x) :
    ∃ y : M, ∃ z w : TangentSpace Iₙ y × TangentSpace Iₙ y, sec (gₜ) z w = 0 ∧
      score (gₜ) B u v - f x ≤ score (gₜ) B z w - f y ∧
      ∀ a, differential (gₜ) B z w a = mvfderiv (I := Iₙ) (f : M → ℝ) y a := by
  obtain ⟨S,hS,hs⟩ := hB
  have ho (s : ℝ) (_ : s ∈ Icc (t - -t/2) (t + -t/2)) (y : M) (hy : y ∉ insert x S)
      (p q : TangentSpace Iₙ y × TangentSpace Iₙ y) :
      test (F.S.metric s) B f p q ≤ test (gₜ) B f u v := by
    have hh := outside (F.S.metric s) (hs y (fun h => hy (mem_insert_of_mem x h)) p q)
    exact (sub_nonpos.mpr (hh.trans (hf y))).trans hp
  obtain ⟨y,_,z,w,hz',hl,hd⟩ := horizontal_contact h (hS.insert x) (mem_insert x S)
    (show 0 < -t/2 by linarith) (by linarith) hz B f ho
  exact ⟨y,z,w,hz',hl,fun a => sub_eq_zero.mp (hd a)⟩

theorem cone_max (F : AncientFlow Iₙ M) (ht : t < 0)
    (hB : Supported B) (β : SmoothBumpFunction Iₙ x) (r : Eₙ)
    (hC : 0 ≤ C) (hε : 0 < ε) {y : M} (hy : chartCost β r y = 0) :
    ∃ z : M, ∃ p q : TangentSpace Iₙ z × TangentSpace Iₙ z,
      sec (F.S.metric t) p q = 0 ∧
      0 ≤ score (F.S.metric t) B p q - C * chartCost β r z - ε * Real.sqrt (chartCost β r z) ∧
      ∀ w : M, ∀ u v : TangentSpace Iₙ w × TangentSpace Iₙ w, sec (F.S.metric t) u v = 0 →
        score (F.S.metric t) B u v - C * chartCost β r w - ε * Real.sqrt (chartCost β r w) ≤
          score (F.S.metric t) B p q - C * chartCost β r z - ε * Real.sqrt (chartCost β r z) := by
  let φ (w : M) := C * chartCost β r w + ε * Real.sqrt (chartCost β r w)
  have hc := (chartCost_smooth β r).continuous
  have hφ : Continuous φ := (continuous_const.mul hc).add
    (continuous_const.mul (Real.continuous_sqrt.comp hc))
  have hn : ∀ w, 0 ≤ φ w := fun w => add_nonneg (mul_nonneg hC (chartCost_nonneg β r w))
    (mul_nonneg hε.le (Real.sqrt_nonneg _))
  simpa only [φ,sub_add_eq_sub_sub] using maximum F ht hB hφ hn (x := y) (by simp [φ,hy])

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
