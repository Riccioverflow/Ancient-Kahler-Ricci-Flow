import KRFSphere.ProductChart

/-! # A spherical product limit obstructs any exact positive target form -/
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


theorem Exact.no_compared_charts [CompactSpace Y] [NeZero (Module.finrank ℝ D)]
    (hq : Exact q B) (hj : ∀ x v, B x (B x v) = -v)
    (hk : IsKahler g U) (C : TwoCharts U) (hv : Parallel.SmoothCharts V J)
    {seq : ℕ → PartialDiffeomorph I₁ I₅ M X ∞} (hl : Compared V B seq)
    (hn : ProductChart J A) (hs : ProductChart J A')
    (ht : ∀ z, z ≠ 0 → ∀ y, A' (z,y) = A (invChart z,y)) : False := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hp (f : Space F → M) (h : ProductChart J f) :
      ∀ᶠ i in atTop, TubeMap B (readJ f (V i)) (fun x => seq i (f x)) ∧
        Patch (readJ f (V i)) := by
    have hc := h.tubes hv hl
    exact hc.and (eventually_patch (h.limit hv)
      (hc.mono (fun _ hi => hi.coeff)) (hc.mono (fun _ hi => hi.square hj)))
  obtain ⟨i,⟨h₁,hn'⟩,h₂,hs'⟩ := ((hp A hn).and (hp A' hs)).exists
  exact hq.no_tamed_tube hj hk C h₁ h₂
    (fun z hz y _ => congrArg (seq i) (ht z hz y)) hn' hs'
    (readJ_overlap hn.regular hs.regular ht _)

theorem Exact.no_spherical_limit [CompactSpace Y] [NeZero (Module.finrank ℝ D)]
    (hq : Exact q B) (hj : ∀ x v, B x (B x v) = -v)
    (hk : IsKahler g U) (C : TwoCharts U) (hv : Parallel.SmoothCharts V J)
    {seq : ℕ → PartialDiffeomorph I₁ I₅ M X ∞} (hl : Compared V B seq)
    (e : (Y × F) ≃ₘ⟮I₆,I₁⟯ M)
    (he : ∀ (x : Y × F) (v : TangentSpace I₆ x),
      mfderiv I₆ I₁ e x (U x.1 v.1,Complex.I • (v.2 : F)) =
        J (e x) (mfderiv I₆ I₁ e x v)) : False := by
  let A := fun r : Space F => e (C.a r.1,r.2)
  let A' := fun r : Space F => e (C.b r.1,r.2)
  have hn : ProductChart J A := of_product e hk he C.ha C.da
  have hs : ProductChart J A' := of_product e hk he C.hb C.db
  have ht (z : ℂ) (hz : z ≠ 0) (y : F) : A' (z,y) = A (invChart z,y) := by
    change e (C.b z,y) = e (C.a (invChart z),y)
    rw [C.change z hz]
  exact hq.no_compared_charts hj hk C hv hl hn hs ht

end AncientKRF.Sphere.Dolbeault
end
