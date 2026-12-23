import KRFComplex.Simultaneous

/-! # Smooth complex and metric limits with a common normalized shrinker potential -/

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

/-- The pullback matrices converge smoothly on a chart cover along the
same subsequence as the spacetime potential. The marked metric, center,
mass and estimates in the original H03 alternative are retained. -/
theorem flat_or_kahler_shrinker (h : F.KappaSolution J κ)
    (p : M) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    (∀ q : M, ComplexEuclidean F J q) ∨
    ∃ (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M)),
    ∃ c : Seed (train h ht hu (fun _ => p)), CompleteLimit c ∧ 2 ≤ n ∧
      (limit c).metric (-1) = (space c).metric ∧
      (∃ d > (0:ℝ), ∀ s < (0:ℝ), d ≤ (-s)*(limit c).scalar s (space c).basepoint ∧
        ∀ x, 0 < (limit c).scalar s x) ∧
      ∃ (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)) (ℓ : ℝ → (space c).M → ℝ),
        Parallel.SmoothCharts (pulledJ c ∘ ψ) (complex c) ∧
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
  rcases h.flat_or_positive with hflat | ⟨a,ha,z,_,hz⟩
  · exact Or.inl hflat
  rcases flat_or_prescribed h p ht hu with hflat |
    ⟨hn,htan,c,hc,he,hs,_,_,_,_,_,hm₀,hpos₀,h1₀,_⟩
  · exact Or.inl hflat
  have hdim := nonsmall hz
  have hd : 2 ≤ n := by simpa using hdim
  obtain ⟨ψ,ℓ,hJ,hl,hm,hw,hheat,hj,hsmooth,hsol,hham⟩ :=
    simultaneous_shrinker c p (fun _ => rfl) hd
  let f : C((space c).M,ℝ) := ⟨ℓ 1,hsmooth.continuous⟩
  have hτ : (1:ℝ) ∈ Icc (1/2 : ℝ) 2 := by norm_num
  have hf (A : Set (space c).M) (hA : IsCompact A) :
      TendstoUniformlyOn (fun i => pulled c p (diag c (ψ i))) f atTop A := by
    intro u hu'
    filter_upwards [hl.2.2 A hA u hu'] with i hi x hx
    have hy := hi (1,x) ⟨hτ,hx⟩
    simp only [Function.uncurry,L,mul_one] at hy
    exact hy
  have hlim (x : (space c).M) : Tendsto (fun i => pulled c p (diag c (ψ i)) x) atTop (𝓝 (f x)) :=
    (hf {x} isCompact_singleton).tendsto_at (mem_singleton x)
  have hi := (diag_mono c).comp hl.1
  have hmass := mass_after_extraction c p (fun _ => rfl) hdim hi f hlim
  obtain ⟨K,hK,k⟩ := Propagation.cap_of_decay h.typeI_bound
  have hg := growth_after_extraction c p (fun _ => rfl) hdim hK k hi f hlim
  have hlow := fun x => (hg x).1
  obtain ⟨x,hx⟩ := has_minimum c f hlow
  obtain ⟨η,hη,hgap⟩ := window_gap c p ha hz hl
  rw [hm₀] at hpos₀ h1₀
  exact Or.inr ⟨hn,htan,c,hc,hd,he,hs,ψ,f,ℓ,hJ,hl,rfl,hm,hw,hheat,hj,
    ⟨hsmooth,hsol,hham⟩,hc.mono.comp hl.1,hf,hmass,hpos₀.trans_eq hmass.symm,
    hmass.trans_le h1₀,compact_levels c f hlow,
    ⟨x,hx,infimum_limit c p (fun _ => rfl) hdim hi f hf x hx⟩,
    η,hη,K,hK,_,distortion_pos (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) hK,
    fun y => ⟨max_le (hgap 1 hτ y) (hlow y),(hg y).2⟩⟩

end Backward
end AncientKRF
end
