import FullKRF.FactorConvergence

/-! # Simultaneous smooth extraction for finitely many dimensions -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


theorem constant_subsequence {ι : Type*} [Finite ι] (f : ℕ → ι) :
    ∃ (σ : ℕ → ℕ) (j : ι), StrictMono σ ∧ ∀ k, f (σ k) = j := by
  have h : ∃ᶠ i in atTop, ∃ j, f i = j := Frequently.of_forall (fun i => ⟨_,rfl⟩)
  obtain ⟨j,hj⟩ := frequently_exists.mp h
  obtain ⟨σ,hσ,h⟩ := extraction_of_frequently_atTop hj
  exact ⟨σ,j,hσ,h⟩

theorem simultaneous_subsequence {ι : Type*} [Fintype ι] (P : ι → (ℕ → ℕ) → Prop)
    (hs : ∀ j σ, P j σ → ∀ τ : ℕ → ℕ, StrictMono τ → P j (σ ∘ τ))
    (he : ∀ j (σ : ℕ → ℕ), ∃ τ : ℕ → ℕ, StrictMono τ ∧ P j (σ ∘ τ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, P j σ := by
  classical
  suffices h : ∀ s : Finset ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ s, P j σ by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨σ,hσ,h⟩ := ih
    obtain ⟨τ,hτ,h'⟩ := he j σ
    refine ⟨σ ∘ τ,hσ.comp hτ,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact h'
    · exact hs k σ (h k hk) τ hτ

theorem PointedFactor.simultaneous {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (Q : ∀ j, ℕ → PointedFactor.{u} (d j) κ) :
    ∃ (σ : ℕ → ℕ) (P : ∀ j, FactorLimit.{u} (d j) κ),
      StrictMono σ ∧ ∀ j, Nonempty (Convergence (Q j ∘ σ) (P j)) := by
  let H (j : ι) (σ : ℕ → ℕ) := ∃ P, Nonempty (Convergence (Q j ∘ σ) P)
  have hs (j : ι) (σ : ℕ → ℕ) (h : H j σ) (τ : ℕ → ℕ) (hτ : StrictMono τ) :
      H j (σ ∘ τ) := by
    obtain ⟨P,⟨c⟩⟩ := h
    exact ⟨P,⟨c.subseq hτ⟩⟩
  have he (j : ι) (σ : ℕ → ℕ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧ H j (σ ∘ τ) := by
    obtain ⟨τ,P,hτ,h⟩ := extract (Q j ∘ σ)
    exact ⟨τ,hτ,P,h⟩
  obtain ⟨σ,hσ,h⟩ := simultaneous_subsequence H hs he
  unfold H at h
  choose P hP using h
  exact ⟨σ,P,hσ,hP⟩

end Paper
end AncientKRF
end
