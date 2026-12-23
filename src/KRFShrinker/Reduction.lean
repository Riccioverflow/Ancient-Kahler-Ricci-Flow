import KRFSpacetime.Mass
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.RicciSoliton

/-! # The analytic obligations for the interior slice of the blow-down

The two PDEs below are explicit hypotheses of the reduction.
The definition of a convergent sequence is independent of them.
-/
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
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Operator

def slab := RealTimeInterval.openInterval (1/2) 2 1 (by norm_num)

def Heat (c : Seed B) (ℓ : ℝ → (space c).M → ℝ) : Prop :=
  IsHeatPotOn slab (reverseFamily (flowG (limit c)) 0)
    (fun τ x => -(limit c).scalar (0 - τ) x)
    (fun τ => perelmanDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) τ (ℓ τ))

def HJ (c : Seed B) (ℓ : ℝ → (space c).M → ℝ) : Prop :=
  ∀ τ ∈ Ioo (1/2 : ℝ) 2, ∀ x, 2 * deriv (fun r => ℓ r x) τ +
    normGradSqFun ((limit c).metric (-τ)) (ℓ τ) x -
      (limit c).scalar (-τ) x + ℓ τ x / τ = 0

/-- The normalization time can be any interior time of the comparison. -/
theorem shrinker_of_heat_hj (c : Seed B) (ℓ : ℝ → (space c).M → ℝ)
    (hu : Heat c ℓ) (hj : HJ c ℓ) {t : ℝ} (ht : t ∈ Ioo (1/2 : ℝ) 2) :
    ∃ h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (ℓ t),
      gradientRicciSoliton ((limit c).metric (-t)) ⟨ℓ t,h⟩ (1/t) ∧
      hamiltonNormalized ((limit c).metric (-t)) ⟨ℓ t,h⟩ (1/t) := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  have he : (reverseFamily (flowG (limit c)) 0).metric t = (limit c).metric (-t) := by
    change (limit c).metric (0-t) = _
    rw [zero_sub]
  rw [← he]
  apply gradientRicciSoliton_and_hamiltonNormalized_of_conjugate_density_and_hamilton_jacobi
    (limit c) (full c).solution 0 ℓ hu (t := t) ht ht0 (show 0-t < 0 from sub_neg.mpr ht0)
  intro r hr _ x
  simpa only [reverseFamily,flowG,zero_sub,normGradSqFun_def,
    DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun] using hj r hr x

/-- On the marked slice the normalization constant is exactly one. -/
theorem shrinker_at_one_of_heat_hj (c : Seed B) (ℓ : ℝ → (space c).M → ℝ)
    (f : (space c).M → ℝ) (he : ℓ 1 = f) (hu : Heat c ℓ) (hj : HJ c ℓ) :
    ∃ h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f,
      gradientRicciSoliton (space c).metric ⟨f,h⟩ 1 ∧
      hamiltonNormalized (space c).metric ⟨f,h⟩ 1 := by
  have h1 : (limit c).metric (-1) = (space c).metric := by
    change metric c (-1+1) = _
    rw [neg_add_cancel,initial]
  have h := shrinker_of_heat_hj c ℓ hu hj (t := 1) (by norm_num)
  rw [h1,he,div_one] at h
  exact h

end Backward
end AncientKRF
end
