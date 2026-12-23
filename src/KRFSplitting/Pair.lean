import KRFSplitting.Evolution
import KRFSplitting.Moving

/-! # Evolution of Ricci on vectors moved by the Ricci endomorphism. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.TimeInterval
variable {S : SolutionFamily (I := I) (M := M)}

omit [I.Boundaryless] [CompleteSpace E] in
theorem sharp_eq_raised (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    ricciSharp g x v = ricEndoRaisedFib g x v := by
  apply inner_ext_at g x
  intro w
  rw [inner_ricciSharp, inner_ricEndoRaisedFib]

def lapRic (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (v w : TangentSpace I x) : ℝ :=
  metricTraceFirstTwo0SAt (S.metric t) (ricciNabla2WeakMaximumPrinciple S t x) (vec2 v w)

theorem ricci_fixed_deriv (hs : IsSolutionOn S (RealTimeInterval.univ 0))
    (t : ℝ) (hk : IsKahler (S.metric t) J) (x : M) (hb : BKAt (S.metric t) J x)
    (v w : TangentSpace I x) :
    HasDerivAt (fun s => ricciTensor (S.metric s) x v w)
      (lapRic S t x v w + 2 * curvatureRicciContractionAt (S.metric t) x (vec2 v w) -
        2 * ricciTensor (S.metric t) x (ricciSharp (S.metric t) x v) w) t := by
  have hd := ricciPairDeriv S hs ⟨t,Set.mem_univ _⟩ x v w
  have he : HasDerivAt (fun s => metricRicciAt (S.metric s) x (vec2 v w))
      (lapRic S t x v w + ricciReactAt S t x (vec2 v w)) t :=
    hasDerivWithinAt_univ.mp hd
  simp_rw [metricRicciAt_apply_eq_ricciTensor] at he
  refine he.congr_deriv ?_
  rw [geometric_reaction S t hk x hb, sharp_eq_raised, ← ricciQuadAt_eq, add_sub_assoc]
  rfl

theorem ricci_moving_deriv (hs : IsSolutionOn S (RealTimeInterval.univ 0))
    (t : ℝ) (hk : IsKahler (S.metric t) J) (x : M) (hb : BKAt (S.metric t) J x)
    {v w : ℝ → TangentSpace I x}
    (hv : HasDerivAt v (ricciSharp (S.metric t) x (v t)) t)
    (hw : HasDerivAt w (ricciSharp (S.metric t) x (w t)) t) :
    HasDerivAt (fun s => ricciTensor (S.metric s) x (v s) (w s))
      (lapRic S t x (v t) (w t) +
        2 * curvatureRicciContractionAt (S.metric t) x (vec2 (v t) (w t))) t := by
  have hsymm : ricciTensor (S.metric t) x (v t) (ricciSharp (S.metric t) x (w t)) =
      ricciTensor (S.metric t) x (ricciSharp (S.metric t) x (v t)) (w t) := by
    rw [← inner_ricciSharp, ricciTensor_symm, ← inner_ricciSharp_right]
  have h := Moving.pair_deriv (A := fun s => ricciTensor (S.metric s) x)
    (ricci_fixed_deriv hs t hk x hb) hv hw
  exact h.congr_deriv (by rw [hsymm]; ring)

end AncientKRF
