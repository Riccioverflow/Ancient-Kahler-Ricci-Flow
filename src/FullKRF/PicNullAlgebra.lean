import FullKRF.PicZeroAction
import FullKRF.PicFlowHessian
import FullKRF.PicNullRow

/-! # Null planes of an ancient flow or shrinker satisfy the rank and Jacobi identities -/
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

omit [SigmaCompactSpace M] in
theorem Inward.null_value (hi : Inward G) (hp : ∀ y, PIC2 (paperRm G y))
    (hz : sec G u v = 0) :
    value (curvatureQuadraticCombination G (metricRm04 G) x) u v ≤ 0 := by
  have hs : supports (fun _ _ _ => True) G 1 0 0 := by
    intro y z w _
    simpa only [upper,value_rm,one_mul,zero_mul,add_zero,neg_nonpos] using sec_nonneg (hp y) z w
  have hq := hi _ _ _ _ hs x u v trivial (by rw [upper,value_rm,hz]; ring)
  unfold source at hq
  linarith only [hq]

variable [NeZero n]

theorem flow_null_rank (h : WeakPIC2 F) (ht : t < 0) (hz : sec (gₜ) u v = 0)
    (he : ∀ i j, (gₜ).inner x (e i) (e j) = if i = j then 1 else 0)
    {z w : Vec (Fin d)} (h₁ : lift e z = u) (h₂ : lift e w = v) :
    ((coordinates (gₜ) e).gram z w).rank ≤ d ∧
    (coordinates (gₜ) e).gram z w * dual ((coordinates (gₜ) e).gram z w) = 0 :=
  null_rank (h t ht.le x) hz (flow_null_values h ht hz).1.le he h₁ h₂

theorem shrinker_null_rank [ConnectedSpace M] {f : C^∞⟮Iₙ,M;ℝ⟯}
    (h : RicciShrinker G f) (hp : ∀ y, PIC2 (paperRm G y)) (hz : sec G u v = 0)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    {z w : Vec (Fin d)} (h₁ : lift e z = u) (h₂ : lift e w = v) :
    ((coordinates G e).gram z w).rank ≤ d ∧
    (coordinates G e).gram z w * dual ((coordinates G e).gram z w) = 0 :=
  null_rank (hp x) hz ((h.inward hp).null_value hp hz) he h₁ h₂

namespace Jacobi

def NullAlgebra (G : SmoothRiemannianMetric Iₙ M) (x : M) : Prop :=
  ∀ a b : TangentSpace Iₙ x, paperRm G x a b a b = 0 → NullRelations G a b

theorem flow_algebra (h : WeakPIC2 F) (ht : t < 0) (x : M) : NullAlgebra (gₜ) x := by
  intro a b hz
  obtain ⟨hc,hm⟩ := relations (h t ht.le x) hz
    (flow_null_values h ht ((real_sec (gₜ) a b).trans hz)).1.le
  exact ⟨real_flow_null h ht hz,hc,hm⟩

theorem shrinker_algebra [ConnectedSpace M] {f : C^∞⟮Iₙ,M;ℝ⟯}
    (h : RicciShrinker G f) (hp : ∀ y, PIC2 (paperRm G y)) (x : M) :
    NullAlgebra G x := by
  intro a b hz
  have hv := (real_sec G a b).trans hz
  obtain ⟨hc,hm⟩ := relations (hp x) hz ((h.inward hp).null_value hp hv)
  refine ⟨?_,hc,hm⟩
  intro c d
  have hh := shrinker_null h hp hv (c,0) (d,0)
  have ha := Eternal.algebraic G x
  simpa [first_pair ha,starVec,extendPair,zero₁ ha,zero₂ ha] using hh

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
