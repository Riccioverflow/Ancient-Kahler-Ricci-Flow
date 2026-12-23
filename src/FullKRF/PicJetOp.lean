import FullKRF.PicRestricted
import FullKRF.CurvatureStabilizer
import KRFRank.LocalSlots
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv

/-! # Both Bianchi identities for the raised curvature derivative -/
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

open CurvatureTrace
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
namespace Jacobi
omit [SigmaCompactSpace M]
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)

theorem dRm_cyclic (G : SmoothRiemannianMetric Iₙ M) (p a b c d : Tx) :
    dRm G x p a b c d + dRm G x p b c a d + dRm G x p c a b d = 0 := by
  obtain ⟨γ,hγ,rfl,hp⟩ := local_curve_with_velocity x p
  change mfderiv 𝓘(ℝ,ℝ) Iₙ γ 0 (1:ℝ) = p at hp
  subst p
  let hc : ContMDiff 𝓘(ℝ,ℝ) Iₙ (2 : ℕ∞) γ := hγ.of_le (by decide)
  let P := parallelTransportSectionOnIcc G γ hc zero_lt_one
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hs (u : TangentSpace Iₙ (γ 0)) : Stationary G γ (P u) 0 :=
    ⟨parallelTransportSectionOnIcc_differentiableAt _ _ _ _ _ h₀,
     parallelTransportSectionOnIcc_covDerivAlong _ _ _ _ _ h₀⟩
  have hh (u v w) := derivative_paper hγ (hs u) (hs v) (hs w) (hs d)
  have he := (((hh a b c).add (hh b c a)).add (hh c a b)).unique <|
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq <|
      Eventually.of_forall fun r => (Eternal.algebraic G (γ r)).bianchi _ _ _ _
  simp only [P,parallelTransportSectionOnIcc_initial] at he
  linarith only [he]

theorem derivative_anti (G : SmoothRiemannianMetric Iₙ M) (p a b : Tx) :
    derivativeOp G p a b = -derivativeOp G p b a := by
  ext z
  apply inner_ext_at G x
  intro w
  rw [LinearMap.neg_apply,map_neg,neg_apply,derivative_eval,derivative_eval,dRm_skew]

def jetOp (G : SmoothRiemannianMetric Iₙ M) (p : Tx) : Rigidity.Operator Tx := by
  have ha (a b c : Tx) :
      derivativeOp G p (a+b) c = derivativeOp G p a c + derivativeOp G p b c := by
    ext z
    apply inner_ext_at G x
    intro w
    rw [LinearMap.add_apply,map_add,add_apply,derivative_eval,derivative_eval,derivative_eval,dRm_add]
  have hm (r : ℝ) (a b : Tx) : derivativeOp G p (r • a) b = r • derivativeOp G p a b := by
    ext z
    apply inner_ext_at G x
    intro w
    rw [LinearMap.smul_apply,map_smul,smul_apply,smul_eq_mul,derivative_eval,derivative_eval,dRm_smul]
  refine LinearMap.mk₂ ℝ (derivativeOp G p) ha hm ?_ ?_
  · intro a b c
    rw [derivative_anti,ha,derivative_anti G p b a,derivative_anti G p c a]
    abel
  intro r a b
  rw [derivative_anti,hm,derivative_anti G p b a,smul_neg,neg_neg]

theorem jet_cyclic (G : SmoothRiemannianMetric Iₙ M) (p a b c : Tx) :
    jetOp G p a b c + jetOp G p b c a + jetOp G p c a b = 0 := by
  apply inner_ext_at G x
  intro d
  change G.inner x (derivativeOp G p a b c + derivativeOp G p b c a +
    derivativeOp G p c a b) d = _
  simp only [map_add,add_apply,derivative_eval,dRm_cyclic,map_zero,zero_apply]

theorem jet_bianchi (G : SmoothRiemannianMetric Iₙ M) (p a b : Tx) :
    jetOp G p a b + jetOp G a b p + jetOp G b p a = 0 := by
  ext z
  apply inner_ext_at G x
  intro w
  change G.inner x (derivativeOp G p a b z + derivativeOp G a b p z +
    derivativeOp G b p a z) w = G.inner x 0 w
  simp only [map_add,add_apply,derivative_eval,dRm_bianchi,map_zero,zero_apply]

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
