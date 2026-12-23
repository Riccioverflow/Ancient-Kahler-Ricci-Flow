import KRFRank.MeanBlowdown
import KRFRank.ParallelScalar
import KRFRank.InteriorLimit
import KRFRank.ParallelCriterion

/-! # A compact nonsymmetric flow leads to a nonsymmetric shrinking soliton unless it splits -/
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

open TwoPlanes DifferentialGeometry.Geometry.Operator

open Symmetry Product
omit [ConnectedSpace M] in
theorem Blowdown.potential_of_parallel (hc : Blowdown F J κ p ht P B f V)
    (hp : Symmetry.ParallelCurvature P.metric) : ∀ x y, f x = f y := by
  let : ConnectedSpace P.M := hc.shrinker.connected
  have hr := hp.scalar_constant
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


omit [CompactSpace M] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem constant_soliton {g : SmoothRiemannianMetric (𝓡 n) M} {c : ℝ} (he : Einstein g c) :
    ∃ f : C^∞⟮𝓡 n,M;ℝ⟯, gradientRicciSoliton g f (2*c) ∧ hamiltonNormalized g f (2*c) := by
  let b : ℝ := (n:ℝ)/2
  let f : C^∞⟮𝓡 n,M;ℝ⟯ := ⟨fun _ => b,contMDiff_const⟩
  refine ⟨f,?_,?_⟩
  · intro x v w
    have hzero : hessFun g (fun _ : M => (0 : ℝ)) x = 0 := by
      change hessFun g (0 : M → ℝ) x = 0
      simpa using congrFun (hessFun_smul g 0 (fun _ : M => (1:ℝ))) x
    have hcst : hessFun g (fun _ => b) x = 0 := by
      simpa [hzero] using hessFun_add_const g b
        (U := univ) (f := fun _ : M => (0:ℝ)) isOpen_univ contMDiffOn_const (mem_univ x)
    change ricciTensor g x v w + hessFun g (fun _ => b) x v w = _
    rw [hcst,he x]
    change c * g.inner x v w + 0 = _
    ring
  intro x
  change metricScalarAt g x +
    g.inner x (gradientFun g (fun _ => b) x) (gradientFun g (fun _ => b) x) = 2*c*b
  rw [he.scalar_value,gradientFun_const,map_zero]
  change (n:ℝ)*c + 0 = 2*c*((n:ℝ)/2)
  ring

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

/-- The metric is an interior time slice of an ancient κ-solution. -/
def SolitonFailure (d : ℕ) : Prop :=
  ∃ (a : ℝ) (B : RicciFactor.{u} d a), CompactSpace B.N ∧
    ∃ t < (0:ℝ), ∃ σ > (0:ℝ), ∃ f : C^∞⟮𝓡 d,B.N;ℝ⟯,
      gradientRicciSoliton (B.flow.S.metric t) f σ ∧
      hamiltonNormalized (B.flow.S.metric t) f σ ∧
      ¬ ParallelCurvature (B.flow.S.metric t)

end Backward
end AncientKRF
end
