import KRFSplitting.Heat

/-!
# The normalized Ricci heat equation obtained from the original ancient solution

This statement is before the parabolic constant rank argument.
All spatial derivatives are those of the induced bundle connections.
-/
noncomputable section
open Bundle Manifold Set CovariantDerivative
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
namespace AncientKRF
set_option maxHeartbeats 1200000
universe u

attribute [local instance] PeakFlow.topology PeakFlow.charted PeakFlow.smooth PeakFlow.t2
  PeakFlow.sigmaCompact PeakFlow.simply

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {κ : ℝ}

structure NormalizedRicciHeat (P : PeakFlow.{u} I κ) (G : RicciGauge P.S) : Prop where
  complex : ∀ t x v, G.U t x (P.J x v) = P.J x (G.U t x v)
  same_rank : ∀ t x, Module.finrank ℝ (G.pulled t x).range =
    Module.finrank ℝ (ricciSharp (P.S.metric t) x).range
  self_adjoint : ∀ t x v w, (P.S.metric 0).inner x (G.pulled t x v) w =
    (P.S.metric 0).inner x v (G.pulled t x w)
  nonnegative : ∀ t x v, 0 ≤ G.pulledForm t x (vec2 v v)
  nullity : ∀ t x v, G.pulledForm t x (vec2 v v) = 0 ↔
    ∀ a b c, paperRm (P.S.metric t) x (G.U t x v) a b c = 0
  heat : ∀ t x v w, HasDerivAt (fun s => G.pulledForm s x (vec2 v w))
      (rawBundleConnLap (P.S.metric t) ((G.pullCov t).multilinear 2)
        (G.pulledForm t) x (vec2 v w) +
        2 * curvatureRicciContractionAt (P.S.metric t) x (vec2 (G.U t x v) (G.U t x w))) t
  bounds : ∀ t x v,
    let Δ := rawBundleConnLap (P.S.metric t) ((G.pullCov t).multilinear 2)
      (G.pulledForm t) x (vec2 v v)
    let dt := deriv (fun s => G.pulledForm s x (vec2 v v)) t
    0 ≤ dt - Δ ∧ dt - Δ ≤ 2 * G.pulledForm t x (vec2 v v)

theorem PeakFlow.normalized_heat (P : PeakFlow.{u} I κ) :
    ∃ G : RicciGauge P.S, NormalizedRicciHeat P G := by
  obtain ⟨G⟩ := exists_ricciGauge P.solution.solution
  have hn (t : ℝ) (x : P.M) (v : TangentSpace I x) :
      0 ≤ G.pulledForm t x (vec2 v v) := by
    rw [G.form_eval, ← G.inner_pulled]
    exact G.pulled_nonneg P.solution t x v
  refine ⟨G, G.commutes P.solution, G.rank_pulled, G.pulled_symm, hn, ?_,
    G.form_heat P.solution, ?_⟩
  · intro t x v
    rw [G.form_eval]
    exact (P.solution.kahler t).ricci_null_iff x (P.solution.bk t x) _
  · intro t x v
    obtain ⟨a,b⟩ := G.form_inequality P.solution t x v
    have hc : 2 * P.S.scalar t x ≤ 2 := by linarith only [(P.peak.bounds t x).2]
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right hc (hn t x v))⟩

end

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.peak_ricci_heat [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ (P : PeakFlow.{u} (𝓡 n) κ) (G : RicciGauge P.S), NormalizedRicciHeat P G := by
  obtain ⟨P⟩ := h.peak_cover fail
  exact ⟨P, P.normalized_heat⟩

end AncientKRF
