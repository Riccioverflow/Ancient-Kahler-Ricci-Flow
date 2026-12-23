import KRFRank.WeightMatching
import KRFRank.WeightCount
import KRFRank.PhaseTrace

/-! # Exact potential gap on the fastest component -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n



local notation "Rk" => Module.finrank ℝ Eu
variable [CompactSpace M] [ConnectedSpace M] [NeZero n]
variable {p q : M} {r : ℝ} {hk : IsKahler G J} {h : StrictShrinker G J f}


theorem FastSlice.trace_gap (H : FastSlice h p q r) :
    f q - f p =
      ((n : ℝ) + Module.finrank ℝ (weightSpace G p r) -
       Module.finrank ℝ (weightSpace G q 0)) * r := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨e,a,he,ha⟩ := weight_basis h.kahler h.positive p
  obtain ⟨u,b,hu,hb⟩ := weight_basis h.kahler h.positive q
  obtain ⟨σ,hσ⟩ := weight_matching h.soliton H.lower H.upper H.same he ha hu hb
  have h₁ (i) : 0 ≤ a i ∧ a i ≤ r := by
    have hi : G.inner p (e i) (e i) = 1 := by simp [he]
    have hl := (ha i).endpoint_signs hi h.soliton h.kahler H.lower
    exact ⟨hl.1 (fun y => (H.range y).1),
      (abs_le.mp (H.bound _ _ _ (unit_nonzero hi) (ha i))).2⟩
  have h₂ (i) : -r ≤ b i ∧ b i ≤ 0 := by
    have hi : G.inner q (u i) (u i) = 1 := by simp [hu]
    have hl := (hb i).endpoint_signs hi h.soliton h.kahler H.upper
    exact ⟨(abs_le.mp (H.bound _ _ _ (unit_nonzero hi) (hb i))).1,
      hl.2 (fun y => (H.range y).2)⟩
  have hh := phase_trace H.pos h₁ h₂ σ hσ
  rw [Fintype.card_fin,weight_count he ha,weight_count hu hb] at hh
  conv_rhs at hh => rw [finrank_euclideanSpace_fin]
  rw [← critical_scalar h.normalized H.upper,← critical_scalar h.normalized H.lower,
    weight_trace hu hb,weight_trace he ha,← hh]
  ring

end Soliton
end AncientKRF
end
