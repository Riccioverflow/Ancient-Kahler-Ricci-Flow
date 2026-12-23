import FullKRF.PicRoundFloor
import FullKRF.ConeRigidity

/-! # From the equality case to the real space form curvature operator -/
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
variable {k R : ℝ}

theorem Lower.space_form [NeZero n] (h : Lower G k) (hf : floor G (1/n))
    (hn : RealPropagation.RicNonneg G x)
    (hk : metricScalarAt G x / n = ((n:ℝ)-1) * k)
    (a b c d : Tx) : paperRm G x a b c d =
      k * (G.inner x a c * G.inner x b d - G.inner x a d * G.inner x b c) := by
  obtain ⟨E,l,he,hl,_,ht⟩ := hn.eigenframe
  have heq := hf.spectrum he hl ht
  subst l
  obtain ⟨p,hp⟩ := lift_onto he (a,0)
  obtain ⟨q,hq⟩ := lift_onto he (b,0)
  obtain ⟨r,hr⟩ := lift_onto he (c,0)
  obtain ⟨s,hs⟩ := lift_onto he (d,0)
  have hh := round_eval (h.cone he) (ric_coordinates he hl)
    (by rwa [Fintype.card_fin,finrank_euclideanSpace_fin]) p q r s
  rw [← bil_lift he,← bil_lift he,← bil_lift he,← bil_lift he,coordinates,frame] at hh
  have ha := Eternal.algebraic G x
  have hv := congrArg Complex.re hh
  simpa [hp,hq,hr,hs,bil,first_pair ha,extendPair,zero₁ ha,zero₂ ha] using hv

theorem Lower.operator [NeZero n] (h : Lower G k) (hf : floor G (1/n))
    (hn : RealPropagation.RicNonneg G x)
    (hk : metricScalarAt G x / n = ((n:ℝ)-1) * k)
    (a b c : Tx) : riemannOp (leviCivitaConnection G) x a b c =
      k • (G.inner x b c • a - G.inner x a c • b) := by
  apply inner_ext_at G x
  intro d
  have hh := h.space_form hf hn hk a b c d
  rw [paperRm,eq_inner_riem,G.symm x d] at hh
  simp only [map_smul,map_sub,smul_apply,sub_apply,smul_eq_mul]
  linear_combination -hh

end Deform

end Isotropic

end Paper
end AncientKRF
end
