import KRFProduct.Plane
import KRFProduct.Transfer

/-! # The global complex line splitting in the normalized eternal limit. -/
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

attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply

def HasPlane (P : PeakFlow.{u} 𝓘(ℝ,E) κ) : Prop :=
  ∃ (d : ℕ) (S : PlaneSplit P.S.metric P.J d),
    Module.finrank ℝ E = d + 2 ∧ ∀ t, SliceNoncollapsed (S.h t) (κ / 4)

theorem HasLine.plane {P : PeakFlow.{u} 𝓘(ℝ,E) κ}
    (L : HasLine P) : HasPlane P := by
  obtain ⟨m,X,Y,hm,_,hy,rot,orth,⟨T⟩⟩ := L
  obtain ⟨d,hd,⟨S⟩⟩ := split_pair T hy rot (orth 0)
  refine ⟨d,S,by omega,?_⟩
  intro t
  have nc := (P.solution.nc t).factor S.F (S.iso t)
  rw [show κ / 4 = κ / 2 / 2 by ring]
  exact half_noncollapsed (S.h t) nc

theorem PeakFlow.plane_alternative [NeZero (Module.finrank ℝ E)]
    (P : PeakFlow.{u} 𝓘(ℝ,E) κ) : PositiveRicci P ∨ HasPlane P :=
  P.line_alternative.imp_right HasLine.plane

end

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.peak_plane [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ P : PeakFlow.{u} (𝓡 n) κ, PositiveRicci P ∨ HasPlane P := by
  obtain ⟨P⟩ := h.peak_cover fail
  exact ⟨P, P.plane_alternative⟩

end AncientKRF
