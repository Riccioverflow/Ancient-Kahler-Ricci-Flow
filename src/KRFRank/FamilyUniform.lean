import KRFRank.FamilyLocal

/-! # One parameter scale across a closed coordinate disk -/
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

open Metric
variable [FiniteDimensional ℝ F]

theorem DominatingChart.uniform (h : DominatingChart J Φ) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ z : ℂ, ‖z‖ ≤ 4 → ∀ y : F, ‖y‖ ≤ 2 →
      RegularAtScale (sprayLinear (E := E) Φ (z,r • y)) r := by
  let : ProperSpace F := FiniteDimensional.proper ℝ _
  let K := closedBall (0:ℂ) 4 ×ˢ closedBall (0:F) 2
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have he : ∀ᶠ t : ℝ × Space F in 𝓝 0 ×ˢ 𝓝ˢ K,
      RegularAtScale (sprayLinear (E := E) Φ (t.2.1,t.1 • t.2.2)) t.1 := by
    apply hk.mem_prod_nhdsSet_of_forall
    rintro ⟨z,y⟩ _
    rw [← nhds_prod_eq]
    let g := fun t : ℝ × Space F => ((t.2.1,t.1 • t.2.2),t.1)
    have hc : Continuous g := by unfold g; fun_prop
    have ht : Tendsto g (𝓝 (0,(z,y))) (𝓝 ((z,0),0)) := by
      simpa only [g,zero_smul] using (hc.continuousAt (x := (0,(z,y)))).tendsto
    exact ht.eventually (h.near z)
  filter_upwards [he.curry] with r hr z hz y hy
  exact hr.self_of_nhdsSet (z,y) ⟨mem_closedBall_zero_iff.mpr hz,mem_closedBall_zero_iff.mpr hy⟩

def scaleParam (r : ℝ) : Space F →L[ℝ] Space F :=
  (ContinuousLinearMap.fst ℝ ℂ F).prod (r • ContinuousLinearMap.snd ℝ ℂ F)

omit [CompleteSpace F] [FiniteDimensional ℝ F] in
theorem scaleParam_apply (r : ℝ) (v : Space F) : scaleParam r v = (v.1,r • v.2) := rfl

omit [CompleteSpace F] [FiniteDimensional ℝ F] in
theorem scaleParam_complex (r : ℝ) (v : Space F) :
    scaleParam r (standard v) = standard (scaleParam r v) := by
  apply Prod.ext
  · rfl
  exact smul_comm r Complex.I v.2

omit [CompleteSpace F] [FiniteDimensional ℝ F] [CompleteSpace E]
    [FiniteDimensional ℝ E] [IsManifold I₁ ∞ M] in
theorem sprayLinear_scale (h : ContMDiff I₃ I₁ ∞ Φ) (r : ℝ) (x v : Space F) :
    sprayLinear (E := E) (Φ ∘ scaleParam r) x v = sprayLinear (E := E) Φ (scaleParam r x) (scaleParam r v) := by
  have hv := mfderiv_comp_apply (f := (scaleParam r : Space F → Space F)) x
    (h.mdifferentiable (by decide) (scaleParam r x))
    ((scaleParam (F := F) r).differentiableAt (x := x)).mdifferentiableAt v
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at hv
  exact hv

end AncientKRF.Sphere.Dolbeault
end
