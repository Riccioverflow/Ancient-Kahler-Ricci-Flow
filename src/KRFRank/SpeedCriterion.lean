import KRFRank.UnequalSpeeds
import KRFRank.LocalCriterion

/-! # The critical rotation weights of one marked limit detect the four-dimensional classification -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 4) M} {J : TangentJ (𝓡 4) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false

variable [CompactSpace M] {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}
  {P : PointedRiemannianManifold.{u} (𝓡 4)} {B : TangentJ (𝓡 4) P.M}
  {f : C^∞⟮𝓡 4, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 4) P.M}

open Soliton DifferentialGeometry.Geometry.Operator

theorem Blowdown.classification_iff_equal_speeds_four
    (hc : Blowdown F J κ p ht P B f V) (h : F.KappaSolution J κ)
    (hu : Tendsto T atTop atTop) :
    Classification F J ↔ ∀ x, gradFun P.metric f x = 0 → EqualSpeeds P.metric x := by
  let : CompactSpace P.M := hc.compact.mpr inferInstance
  let : ConnectedSpace P.M := hc.shrinker.connected
  have hk := hc.shrinker.kahler
  have hs := hc.shrinker.soliton
  rw [hc.classification_iff_potential_four h rfl hu]
  refine ⟨?_,constant_of_equal_speeds hc.shrinker.complete hs hc.normalized hk hc.shrinker.bk⟩
  intro hconst x hx
  obtain ⟨e,a,b,hw⟩ := weight_frame hk (hc.shrinker.bk x) finrank_euclideanSpace_fin
  have hid (t : ℝ) : (action hk f t : P.M → P.M) = id := by
    funext y
    exact action_fixed hk (gradientFun_eq_zero_of_isLocalMin P.metric
      (show IsLocalMin (f : P.M → ℝ) y from Eventually.of_forall fun z => (hconst y z).le)
      (f.contMDiff.mdifferentiable (by simp) y)) t
  have hz (i : Fin 4) (c : ℝ) (he : Weight P.metric x (e i) c) : c = 0 := by
    by_contra hn
    have ht := he.angle_of_identity (by simp [hw.orth]) hk hs hx (hid (Real.pi / c))
    rw [mul_div_cancel₀ _ hn,Real.cos_pi] at ht
    norm_num at ht
  have ha := hz 0 a (by simpa using hw.eigen 0)
  have hb := hz 2 b (by simpa using hw.eigen 2)
  exact ⟨e,a,b,hw,by rw [ha,hb]⟩

theorem Blowdown.asymmetric_of_failure_four
    (hc : Blowdown F J κ p ht P B f V) (h : F.KappaSolution J κ)
    (hu : Tendsto T atTop atTop) (hf : ¬ Classification F J) :
    ∃ (x : P.M) (e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)) (a b : ℝ),
      gradFun P.metric f x = 0 ∧ WeightFrame P.metric x e a b ∧ |a| ≠ |b| ∧ f x ≠ 2 := by
  let : CompactSpace P.M := hc.compact.mpr inferInstance
  let : ConnectedSpace P.M := hc.shrinker.connected
  have hne := mt (hc.classification_iff_potential_four h rfl hu).mpr hf
  push Not at hne
  exact different_weights hc.shrinker.complete hc.shrinker.soliton hc.normalized
    hc.shrinker.kahler hc.shrinker.bk hne

end Backward
end AncientKRF
end
