import FullKRF.PicRoundContact

/-! # A uniform lower bound by the mean sectional curvature -/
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

omit [SigmaCompactSpace M]

theorem Strict.sec_pos (h : Strict G 0) (hu : Balanced G u v) : 0 < sec G u v := by
  simpa [pinch] using h _ _ _ hu

theorem Inward.round_floor (hi : Inward G) (hd : 2 ≤ n) {R : ℝ}
    (ht : ∀ y, metricScalarAt G y = R) (hR : 0 < R)
    (hn : ∀ y, RealPropagation.RicNonneg G y)
    (hf : floor G (1/n)) (hc : IsCompact (planes G)) (h : Strict G 0) :
    Lower G (R/n/((n:ℝ)-1)) := by
  let : NeZero n := ⟨by omega⟩
  intro y a b ha
  have hne : (planes G).Nonempty := ⟨_,y,a,b,ha,rfl⟩
  obtain ⟨p,⟨x,u,v,hu,rfl⟩,hm⟩ := hc.exists_isMinOn hne continuous_fst.continuousOn
  have hm' : Lower G (sec G u v) := fun z c d hz => hm (show
    (sec G c d,rho G c + rho G d,metricScalarAt G z) ∈ planes G from ⟨z,c,d,hz,rfl⟩)
  have hh := hi.round_contact hm' ht hR hf (hn x) (h.sec_pos hu) hu rfl
  have hd' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hd)
  rw [mul_comm] at hh
  exact ((div_le_iff₀ (sub_pos.mpr hd')).mpr hh).trans (hm' y a b ha)

end Deform

end Isotropic

end Paper
end AncientKRF
end
