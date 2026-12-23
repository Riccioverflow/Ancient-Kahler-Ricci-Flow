import FullKRF.ForwardCharts
import FullKRF.ForwardArea

/-! # A strict PIC₂ limit wherever the limiting scalar curvature is positive -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace Forward
variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Samples n M}
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Compactness.Fields


open Isotropic Isotropic.Deform TwoPlanes
namespace Extract
variable (c : Extract B)

theorem strict_limit (hs : 0 < s)
    (h : ∀ i, Holds ((B.flow i).S.metric 0) s ∧ floor ((B.flow i).S.metric 0) s)
    (hp : ∀ x, 0 < c.S.scalar 0 x) : Strict (c.S.metric 0) 0 := by
  intro x u v huv
  let D := fun i => mfderiv (𝓡 n) (𝓡 n) (c.map i) x
  let P := fun i (z : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x) => (D i z.1,D i z.2)
  let g := fun i => (B.flow (c.index i)).S.metric 0
  let H := c.S.metric 0
  have ip := c.pull_converges (le_refl 0) x
  have hm (a : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x) :
      Tendsto (fun i => mag (g i) (P i a)) atTop (𝓝 (mag H a)) :=
    (ip a.1 a.1).add (ip a.2 a.2)
  have hv (i) (a : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x) :
      starVec (P i a) = P i (starVec a) := by simp only [P,starVec,map_neg]
  have hb : Tendsto (fun i => bil (g i) (starVec (P i u)) (P i v)) atTop
      (𝓝 (bil H (starVec u) v)) := by
    simp_rw [hv]
    have h₁ := (ip u.1 v.1).sub (ip (-u.2) v.2)
    have h₂ := (ip u.1 v.2).add (ip (-u.2) v.1)
    let f := fun i => bil (g i) (P i (starVec u)) (P i v)
    change Tendsto f _ _
    rw [show f = fun i => ↑(f i).re + ↑(f i).im * Complex.I from
      funext fun i => (Complex.re_add_im (f i)).symm,← Complex.re_add_im (bil H (starVec u) v)]
    exact h₁.ofReal.add (h₂.ofReal.mul (tendsto_const_nhds (x := Complex.I)))
  have ht (a b d e : TangentSpace (𝓡 n) x) := (c.tensor_limit (le_refl 0) x a b d e).ofReal
  have hz (a b : TangentSpace (𝓡 n) x) :
      Tendsto (fun i => extendPair (paperRm (g i) (c.map i x))
        (starVec (P i u)) (starVec (P i v)) (D i a) (D i b)) atTop
        (𝓝 (extendPair (paperRm H x) (starVec u) (starVec v) a b)) := by
    have hz := ((ht u.1 v.1 a b).sub (ht (-u.2) (-v.2) a b)).add
      (((ht u.1 (-v.2) a b).add (ht (-u.2) v.1 a b)).const_mul Complex.I)
    simp_rw [hv]
    exact hz
  have hq : Tendsto (fun i => sec (g i) (P i u) (P i v)) atTop (𝓝 (sec H u v)) :=
    (Complex.continuous_re.tendsto _).comp (((hz u.1 v.1).sub (hz u.2 v.2)).add
      (((hz u.1 v.2).add (hz u.2 v.1)).const_mul _))
  have he := (tendsto_const_nhds (x := s^2) |>.mul (c.scalar_converges (le_refl 0) x)).mul
    (((hm u).mul (hm v)).sub (hb.norm.pow 2))
  have hh := le_of_tendsto_of_tendsto he hq (.of_forall fun i =>
    (h (c.index i)).1.area (h (c.index i)).2 hs (P i u) (P i v))
  have h' : s^2 * c.S.scalar 0 x ≤ sec H u v := by
    simpa [H,huv.first,huv.second,huv.perp] using hh
  simpa [pinch,H] using (mul_pos (sq_pos_of_pos hs) (hp x)).trans_le h'

end Extract
end Forward

end Paper
end AncientKRF
end
