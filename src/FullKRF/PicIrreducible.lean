import FullKRF.PicJetOp
import FullKRF.SimonsGram
import FullKRF.SimonsVanish

/-! # Parallel curvature at every point with irreducible curvature and a restricted action -/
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
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
namespace Jacobi
open scoped RealInnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

def IrreducibleAt (G : SmoothRiemannianMetric Iₙ M) (x : M) : Prop :=
  ∀ E : Submodule ℝ (TangentSpace Iₙ x),
    (∀ a b, ∀ ⦃z⦄, z ∈ E → operator G x a b z ∈ E) →
    ∀ ⦃z⦄, z ∈ E → z ≠ 0 → ∀ y, y ∈ E

omit [SigmaCompactSpace M] in
theorem RestrictedAction.jet_zero (h : RestrictedAction G x) (hi : IrreducibleAt G x)
    (hd : n ≠ 2) (p : Tx) : jetOp G p = 0 := by
  obtain ⟨H,hr,hd',hs,a,b,hg,hz⟩ := h
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := Iₙ) G x).metric
  let : InnerProductSpace.Core Real Tx := D.toCore
  let : NormedAddCommGroup Tx :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real Tx _ _ _ D.toCore
  let : InnerProductSpace Real Tx :=
    @InnerProductSpace.ofCore Real Tx _ _ _ D.toCore.toCore
  have ip (a b : Tx) : Inner.inner ℝ a b = G.inner x a b :=
    DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D a b
  have hS : Simons.System H.toSubmodule := by
    constructor
    · intro A ha u v
      rw [ip,ip]
      exact hs A ha u v
    intro A B ha hb
    have he := H.lie_mem ha hb
    rw [LieRing.of_associative_ring_bracket] at he
    exact he
  have hR : Simons.Curvature H.toSubmodule (operator G x) := by
    refine ⟨hr,anti G x,cyclic G x,?_⟩
    intro u v z w
    rw [ip,ip,G.symm x _ w,G.symm x _ v]
    have he := (Eternal.algebraic G x).pair_swap u v z w
    rw [paperRm,paperRm,eq_inner_riem,eq_inner_riem] at he
    exact neg_injective he
  have hJ : Simons.Jet H.toSubmodule (fun v : Tx => jetOp G (x := x) v) := by
    refine ⟨fun v => ⟨hd' v,derivative_anti G v,jet_cyclic G v,?_⟩,jet_bianchi G⟩
    intro q r z w
    rw [ip,ip]
    change G.inner x (derivativeOp G v q r z) w = G.inner x (derivativeOp G v z w q) r
    rw [derivative_eval,derivative_eval,dRm_pair]
  have hn : Simons.Nontransitive H.toSubmodule := by
    refine Simons.nontransitive_of_gram (x := a) (y := b) hS ?_ ?_
    · rwa [ip,ip,ip]
    intro A ha
    rw [ip]
    exact hz _ ha
  exact hJ.vanish hS hR hi hn
    (by rw [show Module.finrank ℝ Tx = n from finrank_euclideanSpace_fin]; exact hd) p

omit [SigmaCompactSpace M] in
theorem RestrictedAction.parallel (h : RestrictedAction G x) (hi : IrreducibleAt G x)
    (hd : n ≠ 2) : metricNabla0S G (metricRm04 G) x = 0 := by
  ext v
  have he : v = vec5 (I := Iₙ) (v 0) (v 1) (v 2) (v 3) (v 4) := by
    funext i; fin_cases i <;> rfl
  have hh (p a b c d : Tx) : dRm G x p a b c d = 0 := by
    rw [← derivative_eval]
    change G.inner x (jetOp G p a b c) d = 0
    rw [h.jet_zero hi hd,LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,
      map_zero,zero_apply]
  rw [he,← dRm_eq_vec,hh]
  rfl

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
