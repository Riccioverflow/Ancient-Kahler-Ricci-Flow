import KRFRank.EinsteinBlowdown
import KRFRank.ScalarRank
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar

/-! # Scalar oscillation and the potential of an arbitrary compact blowdown -/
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
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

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
  {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {f : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

theorem Blowdown.scalar_approximation (hc : Blowdown F J κ p ht P B f V) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∃ e : P.M ≃ₘ⟮𝓡 n,𝓡 n⟯ M, ∀ x, |T (σ i) * F.S.scalar (-(T (σ i))) (e x) -
        metricScalarAt P.metric x| < ε := by
  let : CompactSpace P.M := hc.compact.mpr inferInstance
  let : Nonempty P.M := ⟨P.basepoint⟩
  obtain ⟨σ,G,D,hσ,hG,_,hd⟩ := hc.comparisons
  refine ⟨σ,hσ,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.metricScalar_uniform_convergence_of_metricCInf G P.metric hG ε hε
  filter_upwards [(hd univ isCompact_univ).2,eventually_ge_atTop N] with i he hi
  obtain ⟨e,he'⟩ := onto_compact (D i) he.1
  have hg : pullbackMetricCross ((F.dilate (ht (σ i))).metric 0) e = G i := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricCross_inner,he']
    exact ((he.2 x (mem_univ x)).2 v w).symm
  refine ⟨e,fun x => ?_⟩
  have h := hN i hi x
  rw [← hg,metricScalar_cross] at h
  change |(F.dilate (ht (σ i))).scalar 0 (e x) - metricScalarAt P.metric x| < ε at h
  rwa [F.dilate_scalar,zero_sub,mul_neg_one] at h

omit [ConnectedSpace M] in
theorem Blowdown.constant_of_scalar (hc : Blowdown F J κ p ht P B f V)
    (hr : ∀ x y, metricScalarAt P.metric x = metricScalarAt P.metric y) : ∀ x y, f x = f y := by
  let : CompactSpace P.M := hc.compact.mpr inferInstance
  let : Nonempty P.M := ⟨P.basepoint⟩
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.contMDiff.continuous.continuousOn
  have hm : IsLocalMax (f : P.M → ℝ) z := Eventually.of_forall fun x => hz (mem_univ x)
  have hz' : gradFun P.metric f z = 0 := gradientFun_eq_zero_of_isLocalMax P.metric hm
    (f.contMDiff.mdifferentiable (by simp) z)
  have he := hc.normalized z
  rw [hz'] at he
  simp at he
  have eq (x : P.M) : f x = f z := by
    have h := hc.normalized x
    rw [one_mul,hr x z,he] at h
    apply (show f x ≤ f z from hz (mem_univ x)).antisymm
    exact (le_add_of_nonneg_right (EntropyRigidity.gradSq_nonneg P.metric f x)).trans_eq h
  exact fun x y => (eq x).trans (eq y).symm

end Backward
end AncientKRF
end
