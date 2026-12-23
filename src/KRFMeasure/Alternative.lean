import KRFPropagation
import KRFMeasure.Infima

/-! # Fixed-center blow-down and its marked reduced measure -/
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

/-- Any positive scale sequence tending to infinity and any fixed pole.
On the selected subsequence the smooth convergence of the flow and local
uniform convergence of the reduced potentials use the same spatial maps.
The reference metric on the limit is the slice at time −1. -/
theorem flat_or_prescribed (h : F.KappaSolution J κ)
    (p : M) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    (∀ q : M, ComplexEuclidean F J q) ∨
    ∃ (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M)),
    ∃ c : Seed (train h ht hu (fun _ => p)), CompleteLimit c ∧
      (limit c).metric (-1) = (space c).metric ∧
      (∃ d > (0:ℝ), ∀ s < (0:ℝ), d ≤ (-s)*(limit c).scalar s (space c).basepoint ∧
        ∀ x, 0 < (limit c).scalar s x) ∧
      ∃ (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)), StrictMono ψ ∧ StrictMono (index c ∘ ψ) ∧
        (∀ A : Set (space c).M, IsCompact A →
          TendstoUniformlyOn (fun i x =>
            redLength F.S 0 p (compare c (ψ i) x) (T (index c (ψ i)))) f atTop A) ∧
        normalizedShrinkerMass (space c).metric f = asymptoticReducedVolume F.S 0 p ∧
        0 < normalizedShrinkerMass (space c).metric f ∧
        normalizedShrinkerMass (space c).metric f ≤ 1 ∧
        (∀ b : ℝ, IsCompact {x | f x ≤ b}) ∧
        (∃ x, (∀ y, f x ≤ f y) ∧
          Tendsto (fun i => ⨅ y, redLength F.S 0 p y (T (index c (ψ i)))) atTop (𝓝 (f x))) ∧
        ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∃ D > (0:ℝ), ∀ x,
          max η ((max 0 (radial c x-D))^2/4) ≤ f x ∧ f x ≤ K^2 + (radial c x)^2/4 := by

  rcases h.flat_or_positive with hflat | ⟨a,ha,z,_,hz⟩
  · exact Or.inl hflat
  have hdim := nonsmall hz
  have hn : 2 ≤ n := by simpa using hdim
  let nz : NeZero n := ⟨by omega⟩
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let tan : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  obtain ⟨c,hc,he,hs,ψ,f,hψ,hi,hf,hm,hpos,h1,hpr,⟨x,hx⟩,hg⟩ :=
    prescribed h ha hz p ht hu
  refine Or.inr ⟨nz,tan,c,hc,he,hs,ψ,f,hψ,hi,hf,hm,hpos,h1,hpr,⟨x,hx,?_⟩,hg⟩
  exact infimum_limit c p (fun _ => rfl) hdim ((diag_mono c).comp hψ) f hf x hx

end Backward
end AncientKRF
