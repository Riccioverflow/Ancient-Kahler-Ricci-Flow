import FullKRF.PushSymmetric
import FullKRF.FrameVolume
import FullKRF.FluxChange

/-! # Differentiation of the coefficients of the flux -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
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
namespace FormPower

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}
omit [SigmaCompactSpace M]
attribute [local instance] localTwo localOne
variable {w : ∀ z, TangentSpace (𝓡 d) (f z)} {x : M}
open Function


variable (U : Slot l → SmoothField (𝓡 n) M)

def displaced (f : M → N) (w : ∀ z, TangentSpace (𝓡 d) (f z))
    (i : Slot l) : Slot l → ∀ z, TangentSpace (𝓡 d) (f z) :=
  update (fun j => push (n := d) (𝓡 n) f (U j)) i w

omit [T2Space M] [T2Space N] in
theorem displaced_along (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f)
    (hw : Along (n := d) (𝓡 n) f w) (i j : Slot l) :
    Along (n := d) (𝓡 n) f (displaced U f w i j) := by
  by_cases h : j = i
  · subst j
    rw [displaced,update_self]
    exact hw
  rw [displaced,update_of_ne h]
  exact push_along hf (U j)

def coefficient (H : SmoothRiemannianMetric (𝓡 d) N) (K : TangentJ (𝓡 d) N)
    (f : M → N) (w : ∀ z, TangentSpace (𝓡 d) (f z)) (i : Slot l) (x : M) :=
  power (form H K (f x)) l (fun j => displaced U f w i j x)

omit [T2Space M] in
theorem coefficient_smooth (h : IsKahler H K) (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f)
    (hw : Along (n := d) (𝓡 n) f w) (i : Slot l) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (coefficient U H K f w i) :=
  smooth_power_along (displaced_along U hf hw i) h hf

omit [T2Space M] in
theorem deriv_coefficient (h : IsKahler H K) (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f)
    (hw : Along (n := d) (𝓡 n) f w) (i : Slot l) (a : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (coefficient U H K f w i) x a =
    variation (power (form H K (f x)) l)
      (update (fun j => push (n := d) (𝓡 n) f (U j) x) i (w x))
      (update (fun j => alongD H (𝓡 n) f (push (n := d) (𝓡 n) f (U j)) x a) i
        (alongD H (𝓡 n) f w x a)) := by
  refine (deriv_power_along (displaced_along U hf hw i) h hf a).trans ?_
  congr 1
  · exact comp_update (fun q : ∀ z, TangentSpace (𝓡 d) (f z) => q x)
      (fun j => push (n := d) (𝓡 n) f (U j)) i w
  · exact comp_update (fun q => alongD H (𝓡 n) f q x a)
      (fun j => push (n := d) (𝓡 n) f (U j)) i w

end FormPower

end Paper
end AncientKRF
end
