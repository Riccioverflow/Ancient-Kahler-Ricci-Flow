import FullKRF.PicContinuity

/-! # Extension of weak PIC₂ through the terminal slice -/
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

omit [SigmaCompactSpace M] in
theorem sec_nonneg (h : PIC2 (paperRm G x)) (u v : Cx) : 0 ≤ sec G u v := by
  obtain ⟨r,hr,he⟩ := h u v
  rw [sec_cast,Complex.ofReal_inj] at he
  exact he.symm ▸ hr

theorem through_zero (h : ∀ t < 0, ∀ x, PIC2 (paperRm (F.S.metric t) x)) :
    WeakPIC2 F := by
  intro t ht x u v
  refine ⟨sec (F.S.metric t) u v,?_,sec_cast _ _ _⟩
  let τ := fun s : ℝ => min s 0
  have hc : Continuous τ := continuous_id.min continuous_const
  have he := sec_cont F hc continuous_const (fun _ => min_le_right _ _)
    (slot_const t x u.1) (slot_const t x u.2) (slot_const t x v.1) (slot_const t x v.2)
  have hl : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  have hp := le_of_tendsto_of_tendsto tendsto_const_nhds
    (he.continuousWithinAt (s := Iio t)).tendsto
    (hl.mono fun s hs => sec_nonneg
      (h (τ s) ((min_le_left _ _).trans_lt (hs.trans_le ht)) x) u v)
  change 0 ≤ sec (F.S.metric (min t 0)) u v at hp
  rwa [min_eq_left ht] at hp

end Isotropic

end Paper
end AncientKRF
end
