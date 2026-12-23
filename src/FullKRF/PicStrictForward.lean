import FullKRF.PicWindowPinch
import FullKRF.PicAdvance
import FullKRF.PicStrict
import FullKRF.CompactPositive
import FullKRF.RealRicciSlice

/-! # Forward persistence of strict PIC₂ on compact simply connected ancient solutions -/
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

omit [SigmaCompactSpace M] in
theorem Holds.half_strict (hi : Holds G s) (hf : floor G s) (hs : 0 < s)
    (hp : ∀ y, 0 < metricScalarAt G y) : Strict G (s/2) := by
  intro y u v hu
  have hm := hi y u v hu
  have h₁ := mul_le_mul_of_nonneg_left (hf.rho_bound u hu.first) hs.le
  have h₂ := mul_le_mul_of_nonneg_left (hf.rho_bound v hu.second) hs.le
  unfold pinch at hm ⊢
  linarith only [hm,h₁,h₂,mul_pos (sq_pos_of_pos hs) (hp y)]

variable [CompactSpace M] [SimplyConnectedSpace M] [NeZero n]
theorem strict_forward (h : RealKappa F κ) (ht : t ≤ b) (hb : b < 0)
    (hi : StrictPIC2 (gₜ)) : StrictPIC2 (F.S.metric b) := by
  have ht' := ht.trans_lt hb
  have hp := h.compact_positive t ht'
  obtain ⟨r,hr,x,a,ha,he⟩ := attained F ht' hp
  have hn : a ≠ 0 := by intro he; simp [he] at ha
  have hr' := h.pic.positive_compact ht' x a hn
  rw [he] at hr'
  have hr₀ := pos_of_mul_pos_left hr' (hp x).le
  have hd : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨s,hs,hh⟩ := (strict_iff.mpr hi).extend (planes_compact F ht')
    (lt_min hr₀ (show 0 < 1/(n:ℝ) by positivity))
  have hf := hr.mono (lt_min_iff.mp hs.2).1.le hp
  have hq : (n:ℝ)*(s/2) < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hd).mp ((half_lt_self hs.1).trans (lt_min_iff.mp hs.2).2)
  obtain ⟨h₁,h₂⟩ := preserve ht hb (fun t ht x => (h.pic t ht.le x).ricci x)
    h.compact_positive (half_pos hs.1) hq (hf.mono (half_lt_self hs.1).le hp)
    (hh.half_strict hf hs.1 hp)
  exact strict_iff.mp (h₁.positive h₂ (half_pos hs.1) (h.compact_positive b hb))

end Deform

end Isotropic

end Paper
end AncientKRF
end
