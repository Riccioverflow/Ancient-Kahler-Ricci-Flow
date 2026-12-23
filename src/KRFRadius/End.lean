import KRFRadius.Escape

/-! # Revised Lemma 3.2 through positive scalar curvature at infinity. -/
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
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

/-- Revised Lemma 3.2 through nondecay along an escaping sequence.
The point of equality is preserved through all dimension reductions. -/
theorem AncientFlow.KappaSolution.peak_at_infinity [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ (P : PeakFlow.{u} (𝓡 n) κ) (m r : ℕ) (k : ℝ) (Q : PeakFlow.{u} (𝓡 m) k),
      Splits P Q r ∧ n = m + 2*r ∧ 2 ≤ m ∧ k = κ/4^r ∧ 0 < k ∧ PositiveRicci Q ∧
      (∃ d : Harnack.Steady.Reduction Q.S Q.solution Q.p, Orbit.Loops d ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r →
          ∃ x, ENNReal.ofReal r < riemannianEDistOf (Q.S.metric 0) Q.p x ∧ ε < Q.S.scalar 0 x) := by
  obtain ⟨P,m,r,k,Q,l,d,b,w,z,i⟩ := h.peak_positive fail
  have : NeZero m := ⟨by omega⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
    simpa using (inferInstance : NeZero m)
  have sol := Harnack.Steady.reduce Q.solution Q.peak i
  have q := Orbit.loops sol Q.peak
  let _ : TopologicalSpace.MetrizableSpace Q.M := Manifold.metrizableSpace (𝓡 m) Q.M
  exact ⟨P,m,r,k,Q,l,d,b,w,z,i,sol,q,Radius.escape sol Q.peak q⟩

end AncientKRF
