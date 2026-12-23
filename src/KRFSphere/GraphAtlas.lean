import KRFSphere.SphericalLimit
import KRFSphere.ComplexAt

/-! # A global complex curve from graphs on reciprocal affine charts -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus.MapConvergence

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
variable {A A' : Space F → M}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {X : Type*} [TopologicalSpace X] [ChartedSpace Z X] [IsManifold 𝓘(ℝ,Z) ∞ X]
  {B : TangentJ 𝓘(ℝ,Z) X} {q : SmoothRiemannianMetric 𝓘(ℝ,Z) X}
local notation "I₅" => 𝓘(ℝ,Z)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]
  [T2Space Y] [SigmaCompactSpace Y] {g : SmoothRiemannianMetric 𝓘(ℝ,D) Y}
  {U : TangentJ 𝓘(ℝ,D) Y}
local notation "I₂" => 𝓘(ℝ,D)


variable [FiniteDimensional ℝ F]
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₆" => ModelWithCorners.prod I₂ 𝓘(ℝ,F)



variable {f g' : ℂ → F} {S S' : StructureMap F} {H : Y × F → X}

omit [FiniteDimensional ℝ F] [SigmaCompactSpace Y] [T2Space Y]
    [IsManifold I₂ ∞ Y] [FiniteDimensional ℝ D] in
theorem two_disk_graph (C : TwoCharts U) (hm : Matches (fun _ => 1) f g')
    (hf : JetBound f 1) (hg : JetBound g' 1) :
    ∃ w : Y → F, w ∘ C.a = f ∧ w ∘ C.b = g' ∧ ∀ x, ‖w x‖ ≤ 1 := by
  let u : OnePoint ℂ → F := OnePoint.rec (C := fun _ => F) (g' 0) f
  let w := u ∘ C.e.symm
  have ha : w ∘ C.a = f := by
    funext z
    simp only [w,Function.comp_apply,C.coe,Homeomorph.symm_apply_apply]
    rfl
  have hb : w ∘ C.b = g' := by
    funext z
    by_cases hz : z = 0
    · simp only [hz,w,Function.comp_apply,C.pole,Homeomorph.symm_apply_apply]
      rfl
    rw [Function.comp_apply,C.change _ hz,hm z hz,one_smul]
    exact congrFun ha _
  refine ⟨w,ha,hb,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := C.e.surjective x
  induction z using OnePoint.rec with
  | infty =>
    rw [← C.pole,show w (C.b 0) = g' 0 from congrFun hb 0]
    exact (norm_fst_le (jet g' 0)).trans (hg.1 _)
  | coe z =>
    rw [← C.coe,show w (C.a z) = f z from congrFun ha z]
    exact (norm_fst_le (jet f z)).trans (hf.1 _)

omit [FiniteDimensional ℝ F] [SigmaCompactSpace Y] [T2Space Y]
    [IsManifold I₂ ∞ Y] [FiniteDimensional ℝ D] [IsManifold I₅ ∞ X] in
theorem complex_graph_atlas (C : TwoCharts U)
    (hn : TubeMap B S (fun r => H (C.a r.1,r.2)))
    (hs : TubeMap B S' (fun r => H (C.b r.1,r.2)))
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g') (hm : Matches (fun _ => 1) f g')
    (h₀ : f 0 = 0) (bf : JetBound f 1) (bg : JetBound g' 1)
    (cf : ComplexGraph S f) (cg : ComplexGraph S' g') :
    ∃ w : Y → F, w (C.a 0) = 0 ∧ (∀ x, ‖w x‖ ≤ 1) ∧
      ∀ x, ComplexAt (D := D) B (fun y => H (y,w y)) x := by
  obtain ⟨w,hwa,hwb,hw⟩ := two_disk_graph C hm bf bg
  refine ⟨w,(congrFun hwa 0).trans h₀,hw,?_⟩
  let ι := fun y => H (y,w y)
  have ha (z : ℂ) (hz : ‖z‖ ≤ 4) : ComplexAt (D := D) B ι (C.a z) := by
    apply ComplexAt.of_chart (C.da z)
    rw [show ι ∘ C.a = (fun z => H (C.a z,f z)) from
      funext fun y => congrArg (fun u => H (C.a y,u)) (congrFun hwa y)]
    exact hn.complexAt hf bf cf z hz
  have hb (z : ℂ) (hz : ‖z‖ ≤ 4) : ComplexAt (D := D) B ι (C.b z) := by
    apply ComplexAt.of_chart (C.db z)
    rw [show ι ∘ C.b = (fun z => H (C.b z,g' z)) from
      funext fun y => congrArg (fun u => H (C.b y,u)) (congrFun hwb y)]
    exact hs.complexAt hg bg cg z hz
  intro x
  obtain ⟨p,rfl⟩ := C.e.surjective x
  induction p using OnePoint.rec with
  | infty =>
    rw [← C.pole]
    exact hb _ (by simp)
  | coe z =>
    by_cases hz : ‖z‖ ≤ 4
    · rw [← C.coe]; exact ha z hz
    obtain ⟨hn,_,hi,_⟩ := recip_basic (x:=z) (by linarith)
    have he : C.b (invChart z) = C.e z := by
      rw [C.change _ (invChart_ne hn),invChart_invChart hn,C.coe]
    rw [← he]
    exact hb _ hi

end AncientKRF.Sphere.Dolbeault
end
