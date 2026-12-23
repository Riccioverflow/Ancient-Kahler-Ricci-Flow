import FullKRF.PicMotion
import FullKRF.RicNonneg
import KRFRank.Pair
import KRFRank.RicciComponents

/-! # Derivative of the Ricci tensor in a real isometric gauge -/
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
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.TimeInterval
variable {S : SolutionFamily (I := 𝓡 n) (M := M)}
section
omit [SigmaCompactSpace M]
theorem real_reaction (S : SolutionFamily (I := 𝓡 n) (M := M)) (t : ℝ)
    (x : M) (hb : RealPropagation.RicNonneg (S.metric t) x) :
    ricciReactAt S t x =
      (2 : ℝ) • curvatureRicciContractionAt (S.metric t) x -
      (2 : ℝ) • ricciQuadAt (S.metric t) (metricRicciAt (S.metric t) x) := by
  obtain ⟨e,ρ,he,hd,_,_⟩ := hb.eigenframe
  have hi := metricInverseInBasis_identity_of_orthonormal (S.metric t) e he
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  refine Module.Basis.ext_multilinear (fun _ : Fin 2 => e) ?_
  intro p
  have hp : (fun i => e (p i)) = vec2 (e (p 0)) (e (p 1)) := by
    funext i
    fin_cases i <;> rfl
  rw [hp]
  change (ricciReactAt S t x) (vec2 (e (p 0)) (e (p 1))) =
    ((2 : ℝ) • curvatureRicciContractionAt (S.metric t) x -
      (2 : ℝ) • ricciQuadAt (S.metric t) (metricRicciAt (S.metric t) x)) (vec2 (e (p 0)) (e (p 1)))
  change _ = 2 * curvatureRicciContractionAt (S.metric t) x (vec2 (e (p 0)) (e (p 1))) -
    2 * ricciQuadAt (S.metric t) (metricRicciAt (S.metric t) x) (vec2 (e (p 0)) (e (p 1)))
  rw [actualReact_comp S t x e identityInvMetric hi, curvatureRicciContractionAt_eq_neg_rm04RicciContractionAt
    (S.metric t) x e he, ← quad_eigen _ x e ρ he hd]
  rw [mul_neg, neg_mul]
  rfl

theorem ricci_fixed_real (hs : IsSolutionOn S (RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (t : ℝ) (ht : t < 0) (x : M) (hb : RealPropagation.RicNonneg (S.metric t) x)
    (v w : TangentSpace (𝓡 n) x) :
    HasDerivAt (fun s => ricciTensor (S.metric s) x v w)
      (lapRic S t x v w + 2 * curvatureRicciContractionAt (S.metric t) x (vec2 v w) -
        2 * ricciTensor (S.metric t) x (ricciSharp (S.metric t) x v) w) t := by
  have hd := ricciPairDeriv S hs ⟨t,ht⟩ x v w
  have he : HasDerivAt (fun s => metricRicciAt (S.metric s) x (vec2 v w))
      (lapRic S t x v w + ricciReactAt S t x (vec2 v w)) t :=
    hd.hasDerivAt (Iic_mem_nhds ht)
  simp_rw [metricRicciAt_apply_eq_ricciTensor] at he
  refine he.congr_deriv ?_
  rw [real_reaction S t x hb, sharp_eq_raised, ← ricciQuadAt_eq, add_sub_assoc]
  rfl


end

theorem ricci_move (P : PastGauge F.S) (ht : t < 0)
    (hb : RealPropagation.RicNonneg (F.S.metric t) x) (a : Tx) :
    HasDerivAt (fun s => ricciTensor (F.S.metric s) x (move P t s a) (move P t s a))
      (lapRic F.S t x a a +
        2 * curvatureRicciContractionAt (F.S.metric t) x (vec2 a a)) t := by
  have h := Moving.pair_deriv (A := fun s => ricciTensor (F.S.metric s) x)
    (ricci_fixed_real F.onPast t ht x hb) (move_deriv P ht a) (move_deriv P ht a)
  refine h.congr_deriv ?_
  rw [move_self,ricciTensor_symm (F.S.metric t) x a (ricciSharp (F.S.metric t) x a)]
  ring

end Isotropic

end Paper
end AncientKRF
end
