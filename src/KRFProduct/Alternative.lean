import KRFProduct.Unit
import KRFProduct.Split

/-! # The first global splitting in the normalized eternal limit. -/
open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
namespace AncientKRF
universe u

attribute [local instance] PeakFlow.topology PeakFlow.charted PeakFlow.smooth PeakFlow.t2
  PeakFlow.sigmaCompact PeakFlow.simply

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {κ : ℝ}
open Product

def HasLine (P : PeakFlow.{u} 𝓘(ℝ,E) κ) : Prop :=
  ∃ (m : ℕ) (X Y : SmoothField 𝓘(ℝ,E) P.M),
    Module.finrank ℝ E = m + 1 ∧ CommonUnit P.S.metric X ∧ CommonUnit P.S.metric Y ∧
      (∀ x, Y x = P.J x (X x)) ∧ (∀ t x, (P.S.metric t).inner x (X x) (Y x) = 0) ∧
      Nonempty (LineSplit P.S.metric X m)

theorem PeakFlow.line_alternative [NeZero (Module.finrank ℝ E)]
    (P : PeakFlow.{u} 𝓘(ℝ,E) κ) : PositiveRicci P ∨ HasLine P := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨X,Y,a,b,c,d⟩ := P.pair hn
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  exact ⟨m,X,Y,hm,a,b,c,d,split_line a P.solution.complete hm⟩

end

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.peak_line [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ P : PeakFlow.{u} (𝓡 n) κ, PositiveRicci P ∨ HasLine P := by
  obtain ⟨P⟩ := h.peak_cover fail
  exact ⟨P, P.line_alternative⟩

end AncientKRF
