import KRFSelection.Select

/-! # A second eternal peak with controlled scalar time derivative. -/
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

open Infinity AtInfinity
open scoped Eternal

/-- Start a second extraction on a single positive Ricci factor. -/
theorem PeakFlow.train (P : PeakFlow.{u} (𝓡 n) κ) (pos : PositiveRicci P) :
    ∃ B : Train P.J κ, Harnack.Steady.Reduction B.S B.h B.p ∧ Slow B ∧
      B.S = P.S ∧ B.p = P.p := by
  have sol := Harnack.Steady.reduce P.solution P.peak pos
  let _ : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace (𝓡 n) P.M
  have z := Radius.escape sol P.peak (Orbit.loops sol P.peak)
  obtain ⟨b,hb⟩ := slow_select sol P.peak z
  exact ⟨⟨P.S,P.p,P.solution,P.peak,b,id,strictMono_id⟩,sol,hb,rfl,rfl⟩

/-- The second peak has the same dimension and the same noncollapsing
constant as the selected factor. Its convergence uses one spatial diagonal. -/
theorem PeakFlow.second (P : PeakFlow.{u} (𝓡 n) κ) (pos : PositiveRicci P) :
    ∃ (B : Train P.J κ) (c : Seed B),
      Harnack.Steady.Reduction B.S B.h B.p ∧ Slow B ∧ B.S = P.S ∧ B.p = P.p ∧
      SmoothOnCompacts c ∧ EternalKappaSolution (family c) (complex c) κ ∧
      ScalarPeak (family c) (space c).basepoint := by
  obtain ⟨B,d,v,s,p⟩ := P.train pos
  obtain ⟨c⟩ := seed_exists B
  exact ⟨B,c,d,v,s,p,smooth_on_compacts c,eternal_kappa c,AtInfinity.peak c⟩

end AncientKRF
