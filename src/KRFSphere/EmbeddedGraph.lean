import KRFSphere.GraphAtlas

/-! # Embedded complex curves in the approximating spaces -/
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


variable [CompactSpace Y] [T2Space X]

/-- The source has its original smooth structure. Only the image planes
are asserted to be complex, not the differential in this parametrization. -/
structure ComplexEmbedding (B : TangentJ I₅ X) (u : Y → X) : Prop where
  embedding : Topology.IsClosedEmbedding u
  regular : ContMDiff I₂ I₅ 1 u
  complex : ∀ x, ComplexAt (D := D) B u x

omit [SigmaCompactSpace Y] [T2Space Y] [IsManifold I₅ ∞ X] in
theorem embedded_graph (hj : ∀ x v, B x (B x v) = -v)
    (hk : IsKahler g U) (C : TwoCharts U) (hv : Parallel.SmoothCharts V J)
    {seq : ℕ → PartialDiffeomorph I₁ I₅ M X ∞} (hl : Compared V B seq)
    (e : (Y × F) ≃ₘ⟮I₆,I₁⟯ M)
    (he : ∀ (x : Y × F) (v : TangentSpace I₆ x),
      mfderiv I₆ I₁ e x (U x.1 v.1,Complex.I • (v.2 : F)) =
        J (e x) (mfderiv I₆ I₁ e x v)) :
    ∀ᶠ i in atTop, ∃ w : Y → F, w (C.a 0) = 0 ∧ (∀ y, ‖w y‖ ≤ 1) ∧
      (∀ y, e (y,w y) ∈ (seq i).source) ∧
      ComplexEmbedding (D := D) B (fun y => seq i (e (y,w y))) := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let : ProperSpace F := FiniteDimensional.proper ℝ _
  let A := fun r : Space F => e (C.a r.1,r.2)
  let A' := fun r : Space F => e (C.b r.1,r.2)
  have hn : ProductChart J A := of_product e hk he C.ha C.da
  have hs : ProductChart J A' := of_product e hk he C.hb C.db
  have ht (z : ℂ) (hz : z ≠ 0) (y : F) : A' (z,y) = A (invChart z,y) := by
    change e (C.b z,y) = e (C.a (invChart z),y)
    rw [C.change z hz]
  let K : Set (Y × F) := univ ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have hp (f : Space F → M) (h : ProductChart J f) :
      ∀ᶠ i in atTop, TubeMap B (readJ f (V i)) (fun x => seq i (f x)) ∧
        Patch (readJ f (V i)) := by
    have hc := h.tubes hv hl
    exact hc.and (eventually_patch (h.limit hv)
      (hc.mono (fun _ hi => hi.coeff)) (hc.mono (fun _ hi => hi.square hj)))
  filter_upwards [hp A hn,hp A' hs,hl _ (hK.image e.contMDiff.continuous)]
      with i h₁ h₂ h₃
  obtain ⟨f,g',hf,hg,hm,h₀,bf,bg,cf,cg,_⟩ := graph_sphere h₁.2 h₂.2
    (readJ_overlap hn.regular hs.regular ht _)
  let H := fun r : Y × F => seq i (e r)
  obtain ⟨w,hw,hb,hc⟩ := complex_graph_atlas (H := H) C h₁.1 h₂.1 hf hg hm h₀ bf bg cf cg
  have hd (y : Y) : e (y,w y) ∈ (seq i).source :=
    h₃.1 ⟨(y,w y),⟨mem_univ _,mem_closedBall_zero_iff.mpr (hb y)⟩,rfl⟩
  let u (y : Y) := seq i (e (y,w y))
  have hu : ContMDiff I₂ I₅ 1 u := fun y => (hc y).regular
  refine ⟨w,hw,hb,hd,hu.continuous.isClosedEmbedding ?_,hu,hc⟩
  intro y z hyz
  exact congrArg Prod.fst (e.injective ((seq i).injOn (hd y) (hd z) hyz))

end AncientKRF.Sphere.Dolbeault
end
