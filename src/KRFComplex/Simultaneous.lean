import KRFComplex.Diagonal
import KRFShrinker.Result
import KRFBackward.Kahler

/-! # A single sequence for the Kähler structure and the soliton potential -/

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

/-- Pass from the fibrewise filter limit in H03 to smooth sequential convergence. -/
theorem smooth_complex_subsequence (c : Seed B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Parallel.SmoothCharts (pulledJ c ∘ ψ) (complex c) := by
  let : ConnectedSpace (space c).M := c.targetConn
  obtain ⟨G,hG,hp⟩ := pulled_parallel c 0 zero_lt_one
  exact Parallel.smooth_subsequence LinearLimit.cofinal hG (complex_limit c) hp

variable [ConnectedSpace M]

/-- All pullbacks use the very same restriction of the original comparison maps. -/
theorem simultaneous_shrinker (c : Seed B) (p : M) (hp : ∀ i, B.p i = p) (hd : 2 ≤ n) :
    ∃ (σ : ℕ → ℕ) (ℓ : ℝ → (space c).M → ℝ),
      Parallel.SmoothCharts (pulledJ c ∘ σ) (complex c) ∧
      WindowLimit c p σ ℓ ∧ WindowMass c p ℓ ∧
      WeakHeat c ℓ ∧ Heat c ℓ ∧ HJ c ℓ ∧
      ∃ hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (ℓ 1),
        gradientRicciSoliton (space c).metric ⟨ℓ 1,hf⟩ 1 ∧
        hamiltonNormalized (space c).metric ⟨ℓ 1,hf⟩ 1 := by
  obtain ⟨ψ,hψ,hJ⟩ := smooth_complex_subsequence c
  obtain ⟨φ,f,hφ,hf⟩ := extract_window c p hp hψ
  obtain ⟨ℓ,_,hl,hm,hw,hheat,hj⟩ := heat_extension c p hf (mass_on_window c p hp hd _ _ hf)
  exact ⟨ψ ∘ φ,ℓ,hJ.comp_subseq hφ,hl,hm,hw,hheat,hj,
    shrinker_at_one_of_heat_hj c ℓ (ℓ 1) rfl hheat hj⟩

end Backward
end AncientKRF
end
