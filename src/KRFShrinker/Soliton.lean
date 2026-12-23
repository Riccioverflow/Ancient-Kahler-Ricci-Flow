import KRFShrinker.Equality

/-! # From mass conservation to a normalized gradient shrinking soliton

The limit is specified only on the closed window. Freezing its values at the
two ends is enough to supply globally defined spatial slices to the test
function argument. All conclusions concern the original values.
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

variable [ConnectedSpace M]

open Set

variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}

/-- The original potential is unchanged throughout the time window. -/
theorem heat_extension (hl : WindowLimit c p σ ℓ) (hm : WindowMass c p ℓ) :
    ∃ f : ℝ → (space c).M → ℝ, EqOn f ℓ (Icc (1/2 : ℝ) 2) ∧
      WindowLimit c p σ f ∧ WindowMass c p f ∧ WeakHeat c f ∧ Heat c f ∧ HJ c f := by
  have hab : (1/2 : ℝ) ≤ 2 := by norm_num
  let f := fun t => ℓ (projIcc (1/2) 2 hab t)
  have he : EqOn f ℓ (Icc (1/2 : ℝ) 2) := by
    intro t ht
    unfold f
    rw [projIcc_of_mem hab ht]
  have hcont : ∀ t, Continuous (f t) := by
    intro t
    have h := (density_potential_cont c p hl).comp
      ((continuous_const (y := projIcc (1/2) 2 hab t)).prodMk
        (continuous_id : Continuous (id : (space c).M → (space c).M)))
    exact h
  have hw : WindowLimit c p σ f := by
    refine ⟨hl.1,hl.2.1.congr ?_,fun A hA => (hl.2.2 A hA).congr_right ?_⟩
    · intro z hz
      exact congrFun (he hz.1) z.2
    · intro z hz
      exact congrFun (he hz.1).symm z.2
  have hmf : WindowMass c p f := by
    intro t ht ht'
    rw [he ht]
    exact hm t ht ht'
  have hweak := weak_eq_of_extension c p hw hmf hcont
  have hheat := heat_of_weak c (density_lip c p hw) hweak
  exact ⟨f,he,hw,hmf,hweak,hheat,hj_of_heat c p hw hheat⟩

theorem shrinker_on_window (hl : WindowLimit c p σ ℓ) (hm : WindowMass c p ℓ)
    {t : ℝ} (ht : t ∈ Ioo (1/2 : ℝ) 2) :
    ∃ h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (ℓ t),
      gradientRicciSoliton ((limit c).metric (-t)) ⟨ℓ t,h⟩ (1/t) ∧
      hamiltonNormalized ((limit c).metric (-t)) ⟨ℓ t,h⟩ (1/t) := by
  obtain ⟨f,he,_,_,_,hu,hj⟩ := heat_extension c p hl hm
  rw [← he (Ioo_subset_Icc_self ht)]
  exact shrinker_of_heat_hj c f hu hj ht

theorem shrinker_at_one (hl : WindowLimit c p σ ℓ) (hm : WindowMass c p ℓ)
    {f : (space c).M → ℝ} (he : ℓ 1 = f) :
    ∃ h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f,
      gradientRicciSoliton (space c).metric ⟨f,h⟩ 1 ∧
      hamiltonNormalized (space c).metric ⟨f,h⟩ 1 := by
  obtain ⟨g,hg,hw,_,_,hu,_⟩ := heat_extension c p hl hm
  exact shrinker_at_one_of_heat c p hw ((hg (by norm_num : (1:ℝ) ∈ Icc (1/2 : ℝ) 2)).trans he) hu

end Backward
end AncientKRF
end
