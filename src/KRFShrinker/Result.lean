import KRFShrinker.Soliton
import KRFSpacetime.Result

/-! # The nonflat branch of the prescribed H03 blow-down has a soliton potential -/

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

/-- All of the H03 nonflat conclusions, with the normalized shrinking soliton
equation for the very same potential at time −1. -/
theorem flat_or_shrinker (h : F.KappaSolution J κ)
    (p : M) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    (∀ q : M, ComplexEuclidean F J q) ∨
    ∃ (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M)),
    ∃ c : Seed (train h ht hu (fun _ => p)), CompleteLimit c ∧ 2 ≤ n ∧
      (limit c).metric (-1) = (space c).metric ∧
      (∃ d > (0:ℝ), ∀ s < (0:ℝ), d ≤ (-s)*(limit c).scalar s (space c).basepoint ∧
        ∀ x, 0 < (limit c).scalar s x) ∧
      ∃ (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)) (ℓ : ℝ → (space c).M → ℝ),
        WindowLimit c p ψ ℓ ∧ ℓ 1 = ⇑f ∧ WindowMass c p ℓ ∧
        WeakHeat c ℓ ∧ Heat c ℓ ∧ HJ c ℓ ∧
        (∃ hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (⇑f),
          gradientRicciSoliton (space c).metric ⟨f,hf⟩ 1 ∧
          hamiltonNormalized (space c).metric ⟨f,hf⟩ 1) ∧
        StrictMono (index c ∘ ψ) ∧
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

  rcases flat_or_spacetime h p ht hu with hflat |
    ⟨hn,htan,c,hc,hd,he,hs,ψ,f,ℓ,hl,hl1,hm,hi,hf,hm1,hpos,h1,hpr,hmin,hg⟩
  · exact Or.inl hflat
  obtain ⟨g,hgℓ,hw,hmw,hweak,hheat,hj⟩ := heat_extension c p hl hm
  have hg1 : g 1 = ⇑f := (hgℓ (by norm_num : (1:ℝ) ∈ Icc (1/2 : ℝ) 2)).trans hl1
  exact Or.inr ⟨hn,htan,c,hc,hd,he,hs,ψ,f,g,hw,hg1,hmw,hweak,hheat,hj,
    shrinker_at_one_of_heat_hj c g (⇑f) hg1 hheat hj,hi,hf,hm1,hpos,h1,hpr,hmin,hg⟩

end Backward
end AncientKRF
end
