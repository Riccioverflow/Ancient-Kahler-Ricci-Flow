import KRFFactor.Pair

/-! # The X-limit before identification with the full shrinker -/
noncomputable section
open Bundle Manifold Set Filter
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
universe u v
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ} [NeZero n]
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

variable {m : ℕ} [NeZero m]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [T2Space (TangentBundle (𝓡 m) X)] [ConnectedSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}

/-- For a fixed splitting, the nonflat factor has a nonflat limit. This is
unconditional on X-noncollapse, injectivity, convergence, or pseudolocality.
The isometry to the separate total-space limit is not asserted here. -/
theorem nonflat_pair
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    (nc : ∀ t ≤ 0, SliceNoncollapsed ((F.S.metric t).prod (G.S.metric t)) κ)
    {a : ℝ} (ha : a ≤ 0) {z : X} (hz : metricRm04At (G.S.metric a) z ≠ 0)
    (p : M) (q : X) (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    ∃ (c : MarkedLimit F p ht) (d : MarkedLimit G q ht)
      (A : TangentJ (𝓡 n) c.P.M) (B : TangentJ (𝓡 m) d.P.M),
      c.σ = d.σ ∧ Tendsto (T ∘ d.σ) atTop atTop ∧
      IsKahler c.P.metric A ∧ IsKahler d.P.metric B ∧
      (∀ x, BKAt c.P.metric A x) ∧ (∀ x, BKAt d.P.metric B x) ∧
      Parallel.SmoothCharts (c.pulledJ J) A ∧ Parallel.SmoothCharts (d.pulledJ U) B ∧
      (∃ C > (0:ℝ), ∀ x, rmNorm d.P.metric x ≤ C) ∧
      (∃ x, 0 < metricScalarAt d.P.metric x ∧ metricRm04At d.P.metric x ≠ 0) ∧
      ∀ ρ, Sphere.StrictPSH (G.S.metric 0) U ρ →
        ∀ K : Set d.P.M, IsCompact K → ∀ᶠ i in atTop,
          ∀ v : ℂ → d.P.M, Sphere.Holomorphic (d.pulledJ U i) v →
            (∀ z, v z ∈ K) → ∀ x y, v x = v y := by
  obtain ⟨c,d,A,B,he,h1,h2,h3,h4,h5,h6⟩ := simultaneous_slices hk hb hi hk' hb' hi' nc p q ht
  exact ⟨c,d,A,B,he,hu.comp d.mono.tendsto_atTop,h1,h2,h3,h4,h5,h6,
    d.bounded hi',d.nonflat hk' hb' hi' ha hz hu,
    fun _ hr _ hK => d.excludes_curves (hk' 0 le_rfl) hr hK⟩

end AncientKRF.Factor
end
