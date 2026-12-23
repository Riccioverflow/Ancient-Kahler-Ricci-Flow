import KRFDrop.Reduction

/-! # Strict dimension reduction at infinity. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Morse
namespace AncientKRF
open Descent Product
set_option maxHeartbeats 1100000
universe u

attribute [local instance] PeakFlow.topology PeakFlow.charted PeakFlow.smooth PeakFlow.t2
  PeakFlow.sigmaCompact PeakFlow.simply
theorem PeakFlow.impossible {n : ℕ} {κ : ℝ} (P : PeakFlow.{u} (𝓡 n) κ) : False := by
  induction n using Nat.strong_induction_on generalizing κ with
  | ind n ih =>
    have hn : 2 ≤ n := by simpa using P.peak.two
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨d,hd,_,⟨Q⟩⟩ := P.drop
    exact ih d (by omega) Q

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

/-- Revised Lemma 3.2. No positive Ricci, curvature operator or topology
assumption beyond the ancient Kähler κ-solution and the manifold setup. -/
theorem AncientFlow.KappaSolution.isTypeI (h : F.KappaSolution J κ) : F.IsTypeI := by
  by_contra fail
  obtain ⟨P⟩ := h.peak_cover fail
  exact P.impossible

theorem AncientFlow.KappaSolution.typeI_bound (h : F.KappaSolution J κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≤ 0, ∀ x, rmNorm (F.S.metric t) x ≤ C / (1 + |t|) :=
  h.isTypeI

end AncientKRF
