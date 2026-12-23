import KRFRank.LiftFrame
import KRFSphere.FrameComparison

/-! # Vertical lifts in local frames of the target manifold -/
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

/-- A family of curves holomorphic in the parameters. The parameter derivative
is onto and the tangents of all graphs with small slope survive projection. -/
structure Spray (J : TangentJ I₁ M) (Φ : Space F → M) : Prop where
  regular : ContMDiff I₃ I₁ ∞ Φ
  holomorphic : ∀ x ∈ tube F, ∀ v, mfderiv I₃ I₁ Φ x (standard v) =
    J (Φ x) (mfderiv I₃ I₁ Φ x v)
  onto : ∀ x ∈ tube F, Surjective (fun v : F => mfderiv I₃ I₁ Φ x (0,v))
  graphs : ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ p : ℂ →L[ℝ] F, ‖p‖ ≤ 1 →
    Injective (fun a : ℂ => mfderiv I₃ I₁ Φ (z,y) (liftGraph p a))
  bounded : ∃ K : Set M, IsCompact K ∧ MapsTo Φ (tube F) K

def sprayLinear (Φ : Space F → M) (x : Space F) : Space F →L[ℝ] E :=
  mfderiv I₃ I₁ Φ x

def sprayEnd (B : TangentJ I₁ M) (a : M) : E →L[ℝ] E := (B a).toContinuousLinearMap

def sprayLift (Φ : Space F → M) (B : TangentJ I₁ M) (x : Space F) : Operator F :=
  liftStructure (sprayLinear Φ x) (sprayEnd B (Φ x))

omit [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem Spray.frame (h : Spray J Φ) (ha : Φ x ∈ (extChartAt I₁ a).source) :
    ContDiffAt ℝ ∞ (extChartAt I₁ a ∘ Φ) x := by
  have hx : Φ x ∈ chartLeviCivitaGoodSet (I := I₁) a := by
    rwa [chartLeviCivitaGoodSet_eq_extChartAt_source]
  exact ((contMDiffAt_extChartAt' (chartLeviCivitaGoodSet_mem_chartAt_source hx)).comp
    x (h.regular x)).contDiffAt

omit [CompleteSpace E] [CompleteSpace F] in
theorem Spray.represent (h : Spray J Φ) (ha : Φ x ∈ (extChartAt I₁ a).source) :
    ∃ L : E →L[ℝ] E, Bijective L ∧
      fderiv ℝ (extChartAt I₁ a ∘ Φ) x = L.comp (sprayLinear Φ x) ∧
      ∀ (B : TangentJ I₁ M) v, Parallel.matrix B a (extChartAt I₁ a (Φ x)) (L v) =
        L (sprayEnd B (Φ x) v) := by
  have hx : Φ x ∈ chartLeviCivitaGoodSet (I := I₁) a := by
    rwa [chartLeviCivitaGoodSet_eq_extChartAt_source]
  let L : E →L[ℝ] E := trivToE I₁ a (Φ x)
  let R : E →L[ℝ] E := trivFromE I₁ a (Φ x)
  have hl : LeftInverse R L := Parallel.from_to hx
  have hr : RightInverse R L := Parallel.to_from hx
  refine ⟨L,⟨hl.injective,hr.surjective⟩,ContinuousLinearMap.ext (fun v => ?_),?_⟩
  · exact (trivToE_mfderiv_eq_fderiv (h.regular.mdifferentiable (by decide) _)
      (chartLeviCivitaGoodSet_mem_chartAt_source hx) v).symm
  exact fun _ _ => Parallel.matrix_vector _ hx _

theorem Spray.lift_frame (h : Spray J Φ) (ht : x ∈ tube F)
    (ha : Φ x ∈ (extChartAt I₁ a).source) (B : TangentJ I₁ M) :
    sprayLift Φ B x = liftEval (liftData (fderiv ℝ (extChartAt I₁ a ∘ Φ) x),
      Parallel.matrix B a (extChartAt I₁ a (Φ x))) := by
  obtain ⟨L,hl,he,hb⟩ := h.represent ha
  rw [he]
  exact (lift_target_change (A := sprayLinear Φ x) (J := sprayEnd B (Φ x)) (h.onto x ht) hl (hb B)).symm

theorem Spray.lift_frame_smooth (h : Spray J Φ) (ht : x ∈ tube F)
    (ha : Φ x ∈ (extChartAt I₁ a).source) :
    ContDiffAt ℝ ∞ (fun y => liftData (fderiv ℝ (extChartAt I₁ a ∘ Φ) y)) x := by
  obtain ⟨L,hl,he,_⟩ := h.represent ha
  have hs : Surjective (vert (fderiv ℝ (extChartAt I₁ a ∘ Φ) x)) := by
    rw [he]
    exact hl.surjective.comp (h.onto x ht)
  exact (liftData_smooth hs).comp x ((h.frame ha).fderiv_right (by simp))

end AncientKRF.Sphere.Dolbeault
end
