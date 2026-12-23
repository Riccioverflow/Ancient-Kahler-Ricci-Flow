import KRFSpacetime.Mass

/-! # The marked blow-down with a single space-time potential and conserved mass -/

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

/-- A simultaneous refinement of the original H03 alternative.
All conclusions use the same seed, sequence, and comparison maps. -/
theorem flat_or_spacetime (h : F.KappaSolution J κ)
    (p : M) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    (∀ q : M, ComplexEuclidean F J q) ∨
    ∃ (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M)),
    ∃ c : Seed (train h ht hu (fun _ => p)), CompleteLimit c ∧ 2 ≤ n ∧
      (limit c).metric (-1) = (space c).metric ∧
      (∃ d > (0:ℝ), ∀ s < (0:ℝ), d ≤ (-s)*(limit c).scalar s (space c).basepoint ∧
        ∀ x, 0 < (limit c).scalar s x) ∧
      ∃ (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)) (ℓ : ℝ → (space c).M → ℝ),
        WindowLimit c p ψ ℓ ∧ ℓ 1 = ⇑f ∧ WindowMass c p ℓ ∧ StrictMono (index c ∘ ψ) ∧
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

  rcases flat_or_prescribed h p ht hu with hflat |
    ⟨hn,htan,c,hc,he,hs,ψ,f,hψ,hi,hf,hm,hpos,h1,hpr,⟨x,hx,hinf⟩,hg⟩
  · exact Or.inl hflat
  have hd : 2 ≤ n := by
    by_contra! hsmall
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ 1 := by
      rw [finrank_euclideanSpace_fin]
      omega
    obtain ⟨d,_,hs'⟩ := hs
    have hz := (hs' (-1) (by norm_num)).2 (space c).basepoint
    exact hz.ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero ((limit c).metric (-1)) _
      (metricRm04At_eq_zero_of_finrank_le_one _ hdim _))
  have ha : AtOne c p ψ f := by
    refine ⟨hψ,?_⟩
    intro A hA u hu'
    simp only [L,mul_one]
    exact hf A hA u hu'
  obtain ⟨φ,ℓ,hφ,hl,hl1⟩ := spacetime_potential c p (fun _ => rfl) ψ f ha
  have hmass := mass_on_window c p (fun _ => rfl) hd _ _ hl
  refine Or.inr ⟨hn,htan,c,hc,hd,he,hs,ψ ∘ φ,f,ℓ,hl,hl1,hmass,hi.comp hφ,?_,
    hm,hpos,h1,hpr,⟨x,hx,hinf.comp hφ.tendsto_atTop⟩,hg⟩
  intro A hA u hu'
  exact hφ.tendsto_atTop.eventually (hf A hA u hu')

end Backward
end AncientKRF
end
