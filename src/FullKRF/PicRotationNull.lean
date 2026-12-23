import FullKRF.PicRicPair
import FullKRF.PicHolonomy

/-! # Full rotations force both components of every balanced null plane into the Ricci kernel -/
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

open Rigidity
namespace Jacobi
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
omit [SigmaCompactSpace M]

theorem variation_at_zero (G : SmoothRiemannianMetric Iₙ M)
    (A : Endₓ) (a b w y : Tx) :
    HasDerivAt (fun r : ℝ => paperRm G x (rotate (r • A) a) (rotate (r • A) b) w y)
      (variation G A a b w y) 0 := by
  simpa only [slot_eval,variation] using rotate_bilinear A (slot G w y) a b

theorem variation_cancel (G : SmoothRiemannianMetric Iₙ M) (A : Endₓ)
    (a b c d w y : Tx)
    (h : ∀ r : ℝ, paperRm G x (rotate (r • A) a) (rotate (r • A) b) w y +
      paperRm G x (rotate (r • A) c) (rotate (r • A) d) w y = 0) :
    variation G A a b w y + variation G A c d w y = 0 := by
  have hh := (variation_at_zero G A a b w y).add (variation_at_zero G A c d w y)
  exact hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall h))

theorem Rotations.ric_null (hk : Rotations G x)
    (h : NullRows G x) (hu : Balanced G u v) (hz : sec G u v = 0) (w : Tx) :
    ricciTensor G x v.1 w = 0 ∧ ricciTensor G x v.2 w = 0 := by
  have he (i z : Tx) (r : ℝ) := (hk i z r).null u v |>.mpr hz
  refine ric_from_pairs hu ?_ ?_ w
  · apply ric_cancel (fun p q => (h.parts hz p q).1)
    intro i z p q
    exact variation_cancel _ _ _ _ _ _ _ _ (fun r => (h.parts (he i z r) p q).1)
  apply ric_cancel (fun p q => (h.parts hz p q).2)
  intro i z p q
  exact variation_cancel _ _ _ _ _ _ _ _ (fun r => (h.parts (he i z r) p q).2)

theorem Rotations.no_null (hk : Rotations G x) (h : NullRows G x)
    (hr : ∀ a : Tx, a ≠ 0 → 0 < ricciTensor G x a a)
    (hu : Balanced G u v) : sec G u v ≠ 0 := by
  intro hz
  have h₁ : v.1 = 0 := by
    by_contra hn
    exact (hr _ hn).ne' (hk.ric_null h hu hz v.1).1
  have h₂ : v.2 = 0 := by
    by_contra hn
    exact (hr _ hn).ne' (hk.ric_null h hu hz v.2).2
  have he := hu.second
  simp [mag,h₁,h₂] at he

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
