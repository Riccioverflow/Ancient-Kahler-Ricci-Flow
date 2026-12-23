import FullKRF.PicBarrierTime
import FullKRF.PicBarrierSpatial

/-! # Suppression of horizontal derivatives at exponential contact points -/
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

omit [SigmaCompactSpace M] in
theorem horizontal_scale (G : SmoothRiemannianMetric Iₙ M) (B : Quad) (f : Fn)
    (u v : Cx) (w : Tx) (c : ℝ) :
    horizontal G B f u v (c • w) = c * horizontal G B f u v w := by
  have he (A : TF₁) (a : Tx) :
      metricNabla0S G A x (vec2 (c • w) a) = c * metricNabla0S G A x (vec2 w a) := by
    rw [← formAt_apply,← formAt_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only [horizontal,he,map_smul,smul_eq_mul]
  ring

theorem divide_bound {q d : ℝ} (hN : 1 ≤ N)
    (hh : N^2 * q^2 ≤ d - 2*N*a) : N * q^2 ≤ |d| + 2*|a| := by
  have hn := zero_lt_one.trans_le hN
  apply le_of_mul_le_mul_left _ hn
  linarith only [hh,le_abs_self d,mul_le_mul_of_nonneg_right hN (abs_nonneg d),
    mul_le_mul_of_nonneg_left (neg_le_abs a) hn.le]

variable [NeZero n]

theorem peak_derivative (ht : t < 0) (hN : 1 ≤ N)
    (hm : ∀ᶠ s in 𝓝 t, ∀ y : M, ∀ p q : TangentSpace Iₙ y × TangentSpace Iₙ y,
      High F B f p q N C r s ≤ High F B f u v N C r t)
    (hd : (N^2)⁻¹ * TwoPlanes.slope (N^2) (C+N*(t-r)^2) (test (gₜ) B f u v) ≤ 1)
    (w : Tx) :
    N * horizontal (gₜ) B f u v w ^ 2 ≤
      (|cost (gₜ) B f u v| + 2*|t-r|) * (gₜ).inner x w w := by
  have hK := pow_pos (zero_lt_one.trans_le hN) 2
  have hε := inv_pos.mpr hK
  have hδ : 0 < (N^2)⁻¹ * TwoPlanes.slope (N^2) (C+N*(t-r)^2) (test (gₜ) B f u v) :=
    mul_pos hε (mul_pos hK (Real.exp_pos _))
  have hs : Touch (gₜ) B f u v (N^2)⁻¹ (N^2) (C+N*(t-r)^2) := hm.self_of_nhds
  have hq := hs.estimate hε.le hδ.le hd
  have htime := time ht (hm.mono (fun s h => h x))
  have hu (z : Tx) (hz : (gₜ).inner x z z = 1) :
      N * horizontal (gₜ) B f u v z ^ 2 ≤ |cost (gₜ) B f u v| + 2*|t-r| := by
    apply divide_bound hN
    apply le_of_mul_le_mul_left _ hδ
    have hl := hs.spatial (F.complete t ht.le) hε hK hz
    dsimp only at htime
    unfold cost
    linarith only [hl,hq,htime]
  by_cases hw : w = 0
  · subst w
    have he := horizontal_scale (gₜ) B f u v (0 : Tx) 0
    simp only [zero_smul,zero_mul] at he
    simp [he]
  obtain ⟨c,hc,hc'⟩ := Orthogonal.exists_unit_scale (gₜ) hw
  have hh := hu _ hc'
  rw [horizontal_scale] at hh
  simp only [map_smul,smul_apply,smul_eq_mul] at hc'
  apply le_of_mul_le_mul_left _ (pow_pos hc 2)
  linear_combination hh - (|cost (gₜ) B f u v| + 2*|t-r|)*hc'

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
