import KRFRank.Point
import KRFDescent.Rechart

/-! # The positive Ricci factor of a κ-solution, with its own noncollapsing constant -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology

namespace AncientKRF.Product
open Descent Whole
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {P : AncientFlow 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {κ : ℝ}

/-- Positivity here refers to all nonzero vectors, also when the factor is a point. -/
structure RicciFactor (d : ℕ) (κ : ℝ) where
  N : Type u
  [topology : TopologicalSpace N]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [smooth : IsManifold (𝓡 d) ∞ N]
  [t2 : T2Space N]
  [sigma : SigmaCompactSpace N]
  [simply : SimplyConnectedSpace N]
  flow : AncientFlow (𝓡 d) N
  complex : TangentJ (𝓡 d) N
  solution : flow.KappaSolution complex κ
  positive : ∀ t ≤ 0, ∀ (x : N) (v : TangentSpace (𝓡 d) x),
    v ≠ 0 → 0 < ricciTensor (flow.S.metric t) x v v

variable {d k : ℕ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

local notation "C" k => 𝓘(ℝ,CSpace k)

/-- One fixed diffeomorphism is holomorphic and isometric on the whole time interval. -/
def Models (B : RicciFactor.{u} d κ) (k : ℕ) (P : AncientFlow 𝓘(ℝ,E) M)
    (J : TangentJ 𝓘(ℝ,E) M) : Prop :=
  ∃ e : (B.N × CSpace k) ≃ₘ⟮(𝓡 d).prod (C k),𝓘(ℝ,E)⟯ M,
    (∀ x v, mfderiv ((𝓡 d).prod (C k)) 𝓘(ℝ,E) e x (Cover.modelRotation B.complex k x v) =
      J (e x) (mfderiv ((𝓡 d).prod (C k)) 𝓘(ℝ,E) e x v)) ∧
    ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e =
      (B.flow.S.metric t).prod (euclideanMetric (E := CSpace k))

theorem model_zero [SimplyConnectedSpace M] (h : P.KappaSolution J κ)
    (hp : ∀ t ≤ 0, ∀ (x : M) (v : TangentSpace 𝓘(ℝ,E) x),
      v ≠ 0 → 0 < ricciTensor (P.S.metric t) x v v) :
    ∃ B : RicciFactor.{u} (Module.finrank ℝ E) κ, Models B 0 P J := by
  let n := Module.finrank ℝ E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let _ := linearRechart (M := M) L
  have : IsManifold (𝓡 n) ∞ M := linearRechart_isManifold (M := M) L ∞
  let Φ : M ≃ₘ⟮𝓡 n,𝓘(ℝ,E)⟯ M := (linearRechartDiffeomorph L ∞).symm
  let Q := Factor.changeModel P Φ
  let U := cross Φ J
  have hq : Q.KappaSolution U κ := by
    obtain ⟨c,hc,hd⟩ := h.bounded
    refine ⟨fun t ht => kahler_cross Φ (h.kahler t ht),
      fun t ht x => bk_cross Φ (h.kahler t ht) x (h.bk t ht _),⟨c,hc,?_⟩,fun t ht => (h.nc t ht).cross Φ⟩
    intro t ht x
    exact (congrArg Real.sqrt (riemannNormSq_cross (P.S.metric t) Φ x)).trans_le (hd t ht _)
  have hr (t : ℝ) (ht : t ≤ 0) (x : M) (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) :
      0 < ricciTensor (Q.S.metric t) x v v := by
    change 0 < ricciTensor (pullbackMetricCross (P.S.metric t) Φ) x v v
    rw [ricciTensor_cross]
    apply hp _ ht
    intro he
    exact hv ((Φ.mfderivToContinuousLinearEquiv (by decide) x).injective (he.trans (map_zero _).symm))
  let B : RicciFactor.{u} n κ := ⟨M,Q,U,hq,hr⟩
  let a := dropPoint (𝓡 n) M
  refine ⟨B,a.trans Φ,?_,?_⟩
  · intro x v
    let A := (𝓡 n).prod (C 0)
    change mfderiv A 𝓘(ℝ,E) (Φ ∘ a) x (Cover.modelRotation U 0 x v) =
      J (Φ (a x)) (mfderiv A 𝓘(ℝ,E) (Φ ∘ a) x v)
    rw [mfderiv_comp x (Φ.contMDiff.mdifferentiableAt (by simp))
      (a.contMDiff.mdifferentiableAt (by simp))]
    have da (w : TangentSpace A x) : mfderiv A (𝓡 n) a x w = w.1 := dropPoint_deriv x w
    change mfderiv (𝓡 n) 𝓘(ℝ,E) Φ (a x)
      (mfderiv A (𝓡 n) a x (Cover.modelRotation U 0 x v)) =
      J (Φ (a x)) (mfderiv (𝓡 n) 𝓘(ℝ,E) Φ (a x) (mfderiv A (𝓡 n) a x v))
    rw [da,da]
    exact cross_apply Φ J x.1 v.1
  · intro t _
    rw [← pullbackMetricCross_trans]
    exact dropPoint_iso _

end AncientKRF.Product
end
