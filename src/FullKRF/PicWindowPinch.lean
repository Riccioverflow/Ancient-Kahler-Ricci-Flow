import FullKRF.PicWindowFloor
import FullKRF.PicWindowPlanes

/-! # Forward preservation and the Einstein endpoint for compact ancient flows -/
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

variable {a : ℝ} [CompactSpace M] [NeZero n]

theorem preserve (hab : a ≤ b) (hb : b < 0)
    (hn : ∀ t < 0, ∀ x, RealPropagation.RicNonneg (F.S.metric t) x)
    (hp : ∀ t < 0, ∀ x, 0 < metricScalarAt (F.S.metric t) x)
    (hs : 0 < s) (hs' : (n:ℝ)*s < 1) (ha : floor (F.S.metric a) s)
    (hi : Strict (F.S.metric a) s) :
    Strict (F.S.metric b) s ∧ floor (F.S.metric b) s := by
  let K := {r | r ∈ Icc a b ∧ ¬ Strict (F.S.metric r) s}
  have hp' : ∀ r ∈ Icc a b, Strict (F.S.metric r) s := by
    intro r hr
    by_contra h
    obtain ⟨t,⟨ht,ht'⟩,hmin⟩ :=
      (strict_failure_compact F hb s).exists_isMinOn (show K.Nonempty from ⟨r,hr,h⟩)
        continuous_id.continuousOn
    have ht0 := ht.2.trans_lt hb
    have hlt : a < t := ht.1.lt_of_ne (by rintro rfl; exact ht' hi)
    have hprev : ∀ q ∈ Ioo a t, Holds (F.S.metric q) s := by
      intro q hq
      apply Strict.holds
      by_contra hq'
      exact hq.2.not_ge (hmin (show q ∈ K from ⟨⟨hq.1.le,hq.2.le.trans ht.2⟩,hq'⟩))
    have hg := holds_endpoint ht0 hlt (hn t ht0) hprev
    have hf := floor_interval ht.1 ht0 hn hp hs' ha (by
      intro q hq
      rcases hq.1.eq_or_lt with h₁|h₁
      · exact h₁ ▸ hi.holds
      rcases hq.2.eq_or_lt with h₂|h₂
      · exact h₂.symm ▸ hg
      exact hprev q ⟨h₁,h₂⟩)
    have hc := contact_of_interval ht0 (hn t ht0) hlt fun q hq => (hprev q hq).supports_pinch
    exact ht' fun y _ _ hu => hc.strict hg hf hs hs'.le (hp t ht0 y) (hn t ht0 y) hu
  exact ⟨hp' _ ⟨hab,le_rfl⟩,floor_interval hab hb hn hp hs' ha fun q hq => (hp' _ hq).holds⟩

omit [SigmaCompactSpace M] [CompactSpace M] [NeZero n] in
theorem Strict.positive (hi : Strict G s) (hf : floor G s) (hs : 0 < s)
    (hp : ∀ y, 0 < metricScalarAt G y) : Strict G 0 := by
  intro y u v h
  have hh := hi y u v h
  unfold pinch at hh ⊢
  have hu := mul_le_mul_of_nonneg_left (hf.rho_bound u h.first) hs.le
  have hv := mul_le_mul_of_nonneg_left (hf.rho_bound v h.second) hs.le
  linarith only [hh,hu,hv,mul_pos (sq_pos_of_pos hs) (hp y)]

theorem ancient_endpoint
    (hn : ∀ t < 0, ∀ x, RealPropagation.RicNonneg (F.S.metric t) x)
    (hp : ∀ t < 0, ∀ x, 0 < metricScalarAt (F.S.metric t) x)
    (hi : ∀ s ∈ Ioo 0 (1/(n:ℝ)), ∀ b < 0, ∃ a ≤ b,
      floor (F.S.metric a) s ∧ Strict (F.S.metric a) s)
    (ht : t < 0) : floor (gₜ) (1/n) ∧ Strict (gₜ) 0 := by
  have hd : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hbd : (0:ℝ) < 1/n := by positivity
  have hall (s : ℝ) (hs : s ∈ Ioo 0 (1/(n:ℝ))) : Strict (gₜ) s ∧ floor (gₜ) s := by
    obtain ⟨a,ha,hf,hg⟩ := hi s hs t ht
    exact preserve ha ht hn hp hs.1 (by rw [mul_comm]; exact (lt_div_iff₀ hd).mp hs.2) hf hg
  obtain ⟨s,hs⟩ := exists_between hbd
  have hh := hall s hs
  refine ⟨?_,hh.1.positive hh.2 hs.1 (hp t ht)⟩
  apply closure_minimal (s := Ioo 0 (1/(n:ℝ))) (fun q hq => (hall q hq).2) (closed_floor (gₜ))
  rw [closure_Ioo hbd.ne]
  exact ⟨hbd.le,le_rfl⟩

end Deform

end Isotropic

end Paper
end AncientKRF
end
