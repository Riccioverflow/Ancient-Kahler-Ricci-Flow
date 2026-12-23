import KRFRank.Step
import KRFSphere.Dimension

/-! # Full Euclidean factor of the original lifted ancient κ-solution -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology

namespace AncientKRF.Product
open Descent Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {P : AncientFlow 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {κ : ℝ}
variable {d k : ℕ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

local notation "C" k => 𝓘(ℝ,CSpace k)

local notation "R" => 𝓘(ℝ,ℝ)
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply

theorem RicciFactor.even (B : RicciFactor.{u} d κ) : Even d := by
  obtain ⟨x⟩ := (inferInstance : Nonempty B.N)
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := B.complex x
  have he := Sphere.even_of_complex A ((B.solution.kahler 0 le_rfl).square x)
  simpa only [finrank_euclideanSpace_fin] using he

theorem positive_model [SimplyConnectedSpace M] (h : P.KappaSolution J κ) :
    ∃ (d k : ℕ) (c : ℝ) (B : RicciFactor.{u} d c),
      Module.finrank ℝ E = d + 2*k ∧ Even d ∧ c = κ / 4^k ∧ Models B k P J := by
  generalize hn : Module.finrank ℝ E = n
  induction n using Nat.strong_induction_on generalizing E M κ with
  | ind n ih =>
    by_cases hp : ∀ t ≤ 0, ∀ (x : M) (v : TangentSpace 𝓘(ℝ,E) x),
        v ≠ 0 → 0 < ricciTensor (P.S.metric t) x v v
    · obtain ⟨B,hb⟩ := model_zero h hp
      exact ⟨_,0,κ,B,by omega,B.even,by simp,hb⟩
    push Not at hp
    obtain ⟨t,ht,x,v,hv,he⟩ := hp
    have h0 := ricci_nonneg (h.kahler t ht) x (h.bk t ht x) v
    rw [metricRicciAt_apply_eq_ricciTensor] at h0
    obtain ⟨l,hl,⟨S⟩⟩ := h.split_plane ht hv (le_antisymm he h0)
    have hd : Module.finrank ℝ (MorseModel l) = l := by simp [MorseModel]
    obtain ⟨d,k,c,B,eq,hd',hc,hm⟩ := ih l (by omega) (S.past_solution h) hd
    refine ⟨d,k+1,c,B,by omega,hd',?_,model_step S h hm⟩
    rw [hc,pow_succ]
    ring

end AncientKRF.Product
end
