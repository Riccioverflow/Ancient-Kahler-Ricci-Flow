import FullKRF.PicContact
import FullKRF.ObcWindow

/-! # A continuous test up to the boundary of the cutoff -/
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

open Harnack.Local
open Orthogonal (WindowData)
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
variable {a : ℝ} {o : M} {W : ℝ → M → ℝ} {U : Set M} {k : ℝ → ℝ}

def gauge (G : SmoothRiemannianMetric Iₙ M) (W δ : ℝ) (u v : Cx) :=
  let B := sec G u v + δ * (mag G u * mag G v)
  max B (W * B + 4 * ‖bil G u v‖^2)

def Bad (F : AncientFlow Iₙ M) (W : ℝ → M → ℝ) (k : ℝ → ℝ)
    (U : Set M) (s : ℝ) : Prop :=
  ∃ x ∈ U, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
    mag (F.S.metric s) u = 1 ∧ mag (F.S.metric s) v = 1 ∧
    bil (F.S.metric s) u u = 0 ∧ gauge (F.S.metric s) (W s x) (k s) u v ≤ 0

theorem gauge_boundary (h : WeakPIC1 F) (ht : t ≤ 0) (hδ : 0 < δ)
    (hu : mag (gₜ) u = 1) (hv : mag (gₜ) v = 1) (hz : bil (gₜ) u u = 0) :
    0 < gauge (gₜ) 0 δ u v := by
  apply lt_max_iff.mpr
  by_cases he : bil (gₜ) u v = 0
  · left
    rw [hu,hv,mul_one,mul_one]
    exact add_pos_of_nonneg_of_pos (weak h ht hz he) hδ
  right
  rw [zero_mul,zero_add]
  exact mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr he) _)

omit [SigmaCompactSpace M] [T2Space M]

theorem gauge_le {r : ℝ} (hW : 0 < r) (h : gauge G r δ u v ≤ 0) :
    test G (4/r) δ u v ≤ 0 := by
  have he := (max_le_iff.mp h).2
  unfold test
  field_simp
  linarith only [he]

theorem gauge_lt {r : ℝ} (hW : 0 < r) (h : test G (4/r) δ u v < 0) :
    gauge G r δ u v < 0 := by
  apply max_lt_iff.mpr
  unfold test at h
  constructor
  · linarith only [h,mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hW.le)
      (sq_nonneg ‖bil G u v‖)]
  field_simp at h
  linarith only [h]

theorem Good.mono {r : ℝ} (hh : Good G x α δ) (h : α ≤ r) : Good G x r δ := by
  intro u v hz
  exact (hh u v hz).trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right h (sq_nonneg _))) le_rfl)

end Isotropic

end Paper
end AncientKRF
end
