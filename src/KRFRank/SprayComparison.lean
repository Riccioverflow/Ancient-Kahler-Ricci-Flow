import KRFRank.SprayLimit
import KRFRank.SprayOverlap

/-! # Deforming a sphere by lifting almost complex structures to a space of parameters -/
noncomputable section
open Bundle Manifold Filter Set Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] InnerProductSpace.complexToReal
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {Φ Ψ : Space F → M} {x : Space F} {a : M}
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
open DifferentialGeometry.Analysis.Calculus.MapConvergence

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {X : Type*} [TopologicalSpace X] [ChartedSpace Z X] [IsManifold 𝓘(ℝ,Z) ∞ X]
  {B : TangentJ 𝓘(ℝ,Z) X}
local notation "I₅" => 𝓘(ℝ,Z)

omit [IsManifold I₁ ∞ M] [IsManifold I₅ ∞ X] in
theorem Spray.projects {σ : ℕ → PartialDiffeomorph I₁ I₅ M X ∞}
    (h : Spray J Φ) (hl : Compared V B σ)
    (hj : ∀ x v, B x (B x v) = -v) :
    ∀ᶠ i : ℕ in atTop, Projects (E := Z) (F := F) B (sprayLift Φ (V i)) (fun x => σ i (Φ x)) ∧
      ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ v, sprayLift Φ (V i) (z,y)
        (sprayLift Φ (V i) (z,y) v) = -v := by
  obtain ⟨K,hk,hm⟩ := h.bounded
  filter_upwards [hl K hk] with i hi
  have hd (x) (hx : x ∈ tube F) :=
    PartialDiffeomorph.isLocalDiffeomorphAt I₁ I₅ ∞ (σ i) (hi.1 (hm hx))
  have hc (x) (hx : x ∈ tube F) := mfderiv_comp_apply x
    ((hd x hx).contMDiffAt.mdifferentiableAt (by decide))
    (h.regular.mdifferentiable (by decide) x)
  refine ⟨?_,?_⟩
  · change Projects B (sprayLift Φ (V i)) (σ i ∘ Φ)
    refine ⟨?_,?_,?_⟩
    · intro z y _ hy
      exact ((hd _ (mem_tube z hy)).contMDiffAt.comp _ (h.regular _)).of_le (by decide)
    · intro z y hz hy p hp v w he
      have ht := mem_tube z hy
      have he' := (hc _ ht (liftGraph p v)).symm.trans (he.trans (hc _ ht (liftGraph p w)))
      exact h.graphs z y hz hy p hp (((hd _ ht).mfderivToContinuousLinearEquiv
        (by decide)).injective he')
    · intro z y _ hy v
      have ht := mem_tube z hy
      have hv : mfderiv I₃ I₁ Φ (z,y) (sprayLift Φ (V i) (z,y) v) =
          V i (Φ (z,y)) (mfderiv I₃ I₁ Φ (z,y) v) :=
        liftStructure_projects (A := sprayLinear Φ (z,y)) (B := sprayEnd (V i) (Φ (z,y)))
          (h.onto _ ht) v
      rw [hc _ ht,hc _ ht,hv,hi.2 _ (hm ht)]
      rfl
  intro z y _ hy v
  have ht := mem_tube z hy
  apply liftStructure_square (A := sprayLinear Φ (z,y)) (J := sprayEnd J (Φ (z,y)))
    (B := sprayEnd (V i) (Φ (z,y))) (h.onto _ ht) (h.holomorphic _ ht)
  intro u
  change V i (Φ (z,y)) (V i (Φ (z,y)) u) = -u
  apply ((hd _ ht).mfderivToContinuousLinearEquiv (by decide)).injective
  change mfderiv I₁ I₅ (σ i) _ _ = mfderiv I₁ I₅ (σ i) _ _
  rw [hi.2 _ (hm ht),hi.2 _ (hm ht),hj,map_neg]

variable [FiniteDimensional ℝ F]

omit [IsManifold I₅ ∞ X] in
theorem Spray.patch {σ : ℕ → PartialDiffeomorph I₁ I₅ M X ∞}
    (h : Spray J Φ) (hv : Parallel.SmoothCharts V J)
    (hl : Compared V B σ) (hj : ∀ x v, B x (B x v) = -v) :
    ∀ᶠ i : ℕ in atTop, Projects (E := Z) (F := F) B (sprayLift Φ (V i)) (fun x => σ i (Φ x)) ∧ Patch (sprayLift Φ (V i)) := by
  have hp := h.projects hl hj
  exact (hp.mono fun i hi => hi.1).and
    (eventually_patch (h.limit hv) (h.smooth hv) (hp.mono fun i hi => hi.2))

omit [IsManifold I₅ ∞ X] in
theorem Spray.compact_image {σ : ℕ → PartialDiffeomorph I₁ I₅ M X ∞}
    (h : Spray J Φ) (h' : Spray J Ψ)
    (he : ∀ z, z ≠ 0 → ∀ y, Ψ (z,y) = Φ (invChart z,y))
    (hv : Parallel.SmoothCharts V J) (hl : Compared V B σ) (hj : ∀ x v, B x (B x v) = -v) :
    ∃ K : Set X, K.Nonempty ∧ IsCompact K ∧ Calculus.DiskCovered B K := by
  obtain ⟨i,⟨h₁,h₂⟩,h₃,h₄⟩ := ((h.patch hv hl hj).and (h'.patch hv hl hj)).exists
  exact Dolbeault.compact_image h₂ h₄ (spray_overlap h.regular he (V i)) h₁ h₃
    (fun z hz y _ => congrArg (σ i) (he z hz y))

end AncientKRF.Sphere.Dolbeault
end
