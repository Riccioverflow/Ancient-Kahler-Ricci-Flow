import KRFDescent.Rechart

/-! # Iterated complex line splitting with the actual intermediate factors. -/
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
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply

/-- Each step uses the very metric, point and complex structure obtained from
the specified isometry. The length counts complex lines. -/
inductive Splits : {n m : ℕ} → {κ k : ℝ} →
    PeakFlow.{u} (𝓡 n) κ → PeakFlow.{u} (𝓡 m) k → ℕ → Prop where
  | refl {n : ℕ} {κ : ℝ} (P : PeakFlow.{u} (𝓡 n) κ) : Splits P P 0
  | step {n d m r : ℕ} {κ k : ℝ}
      {P : PeakFlow.{u} (𝓡 n) κ} {Q : PeakFlow.{u} (𝓡 m) k}
      (L : PlaneSplit P.S.metric P.J d) (dim : n = d + 2)
      (tail : Splits (PlaneSplit.lower (P := P) L).euclidean Q r) : Splits P Q (r + 1)

theorem Splits.indices {n m r : ℕ} {κ k : ℝ}
    {P : PeakFlow.{u} (𝓡 n) κ} {Q : PeakFlow.{u} (𝓡 m) k} (h : Splits P Q r) :
    n = m + 2*r ∧ k = κ/4^r := by
  induction h with
  | refl => simp
  | @step n d m r κ k P Q L dim _ ih =>
    refine ⟨by omega, ?_⟩
    rw [ih.2,pow_succ',div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_assoc]

/-- A positive-dimensional base follows from the scalar peak, so this
induction also covers the smallest possible real dimension. -/
theorem PeakFlow.reduction {n : ℕ} {κ : ℝ} (P : PeakFlow.{u} (𝓡 n) κ) :
    ∃ (m r : ℕ) (k : ℝ) (Q : PeakFlow.{u} (𝓡 m) k), Splits P Q r ∧ PositiveRicci Q := by
  induction n using Nat.strong_induction_on generalizing κ with
  | ind n ih =>
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by have := P.peak.two; omega⟩
    rcases P.plane_alternative with h|⟨d,L,dim,_⟩
    · exact ⟨n,0,κ,P,.refl _,h⟩
    · have e : n = d + 2 := by simpa using dim
      obtain ⟨m,r,k,Q,t,p⟩ := ih d (by omega) (PlaneSplit.lower (P := P) L).euclidean
      exact ⟨m,r+1,k,Q,.step L e t,p⟩

end AncientKRF
