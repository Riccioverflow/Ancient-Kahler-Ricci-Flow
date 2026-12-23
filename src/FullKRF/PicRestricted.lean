import FullKRF.PicNullDerivative

/-! # A common nontransitive algebra for curvature and its first derivative at real null planes -/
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
namespace Jacobi

attribute [local instance 100] LieRing.ofAssociativeRing

def RestrictedAction (G : SmoothRiemannianMetric Iₙ M) (x : M) : Prop :=
  ∃ (H : LieSubalgebra ℝ (Module.End ℝ (TangentSpace Iₙ x))),
    (∀ p q, operator G x p q ∈ H) ∧
    (∀ y p q, derivativeOp G y p q ∈ H) ∧
    (∀ L ∈ H, Skew (G.inner x).toBilinForm L) ∧
    ∃ a b : TangentSpace Iₙ x, 0 < G.inner x a a * G.inner x b b - G.inner x a b ^ 2 ∧
      ∀ L ∈ H, G.inner x (L a) b = 0

theorem flow_restricted [NeZero n] (h : WeakPIC2 F) (ht : t < 0)
    {a b : TangentSpace Iₙ x} (hz : paperRm (gₜ) x a b a b = 0)
    (hg : 0 < (gₜ).inner x a a * (gₜ).inner x b b - (gₜ).inner x a b ^ 2) :
    RestrictedAction (gₜ) x := by
  have ha := flow_algebra h ht x
  exact ⟨ha.lie,ha.mem,derivative_mem h ht,fun _ hl => hl.1,
    a,b,hg,fun _ hl => hl.2 a b hz⟩

theorem noncompact_restricted [ConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (ht : t < 0) : ∃ x, RestrictedAction (gₜ) x := by
  have hd := hn.two_le
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,a,b,hg,he⟩ := noncompact_null_row h hi hn ht
  refine ⟨x,flow_restricted h.pic ht ?_ hg⟩
  rw [paperRm,eq_inner_riem,he,map_zero,neg_zero]

theorem shrinker_restricted [ConnectedSpace M] [NeZero n] {f : C^∞⟮Iₙ,M;ℝ⟯}
    (h : RicciShrinker G f) (hp : ∀ z, PIC2 (paperRm G z))
    {a b : TangentSpace Iₙ x} (hz : paperRm G x a b a b = 0)
    (hg : 0 < G.inner x a a * G.inner x b b - G.inner x a b ^ 2) : RestrictedAction G x := by
  have ha := shrinker_algebra h hp x
  refine ⟨ha.lie,ha.mem,?_,fun _ hl => hl.1,a,b,hg,fun _ hl => hl.2 a b hz⟩
  intro y p q
  refine ⟨derivative_skew _ _ _ _,?_⟩
  intro u v he
  rw [derivative_eval,dRm_pair,shrinker_null_derivative h hp he]

omit [SigmaCompactSpace M] in
theorem restricted_iff :
    RestrictedAction G x ↔
    ∃ a b : Tx, 0 < G.inner x a a * G.inner x b b - G.inner x a b ^ 2 ∧
      ∃ H : LieSubalgebra ℝ (Module.End ℝ Tx),
        (∀ p q, operator G x p q ∈ H) ∧
        (∀ y p q, derivativeOp G y p q ∈ H) ∧
        (∀ L ∈ H, Skew (G.inner x).toBilinForm L) ∧ rotation G a b ∉ H ∧
        (∀ L ∈ H, G.inner x (L a) b = 0) := by
  constructor
  · rintro ⟨H,hr,hd,hs,a,b,hg,hl⟩
    refine ⟨a,b,hg,H,hr,hd,hs,fun hm => hg.ne' ?_,hl⟩
    have he := hl _ hm
    change G.inner x (G.inner x a a • b - G.inner x b a • a) b = 0 at he
    simpa only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,G.symm x b a,pow_two] using he
  rintro ⟨a,b,hg,H,hr,hd,hs,_,hl⟩
  exact ⟨H,hr,hd,hs,a,b,hg,hl⟩

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
