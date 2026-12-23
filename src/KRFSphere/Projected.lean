import KRFSphere.SphericalLimit

/-! # Projection of product coordinates through a holomorphic local diffeomorphism -/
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


variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
  {K : TangentJ 𝓘(ℝ,E) N} {f : N → M}

omit [IsManifold I₁ ∞ M] [IsManifold I₁ ∞ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem ProductChart.post {A : Space F → N} (h : ProductChart K A)
    (hf : ∀ x, IsLocalDiffeomorphAt I₁ I₁ ∞ f x)
    (hj : ∀ x v, mfderiv I₁ I₁ f x (K x v) = J (f x) (mfderiv I₁ I₁ f x v)) :
    ProductChart J (f ∘ A) := by
  refine ⟨fun x => (h.regular x).comp I₁ M (hf (A x)),?_,?_⟩
  · intro x v
    have hd := mfderiv_comp_apply x ((hf (A x)).contMDiffAt.mdifferentiableAt (by decide))
      ((h.regular x).contMDiffAt.mdifferentiableAt (by decide))
    rw [hd,hd,h.holomorphic,hj]
    rfl
  obtain ⟨W,hw,hm⟩ := h.bounded
  have hc : ContMDiff I₁ I₁ ∞ f := fun x => (hf x).contMDiffAt
  exact ⟨f '' W,hw.image hc.continuous,fun _ hx => mem_image_of_mem _ (hm hx)⟩

theorem Exact.no_spherical_cover [CompactSpace Y] [NeZero (Module.finrank ℝ D)]
    (hq : Exact q B) (hj : ∀ x v, B x (B x v) = -v)
    (hk : IsKahler g U) (C : TwoCharts U) (hv : Parallel.SmoothCharts V J)
    {seq : ℕ → PartialDiffeomorph I₁ I₅ M X ∞} (hl : Compared V B seq)
    (hf : ∀ x, IsLocalDiffeomorphAt I₁ I₁ ∞ f x)
    (hi : ∀ x v, mfderiv I₁ I₁ f x (K x v) = J (f x) (mfderiv I₁ I₁ f x v))
    (e : (Y × F) ≃ₘ⟮I₆,I₁⟯ N)
    (he : ∀ (x : Y × F) (v : TangentSpace I₆ x),
      mfderiv I₆ I₁ e x (U x.1 v.1,Complex.I • (v.2 : F)) =
        K (e x) (mfderiv I₆ I₁ e x v)) : False := by
  have hn := (of_product e hk he C.ha C.da).post hf hi
  have hs := (of_product e hk he C.hb C.db).post hf hi
  apply hq.no_compared_charts hj hk C hv hl hn hs
  intro z hz y
  change f (e (C.b z,y)) = f (e (C.a (invChart z),y))
  rw [C.change z hz]

end AncientKRF.Sphere.Dolbeault
end
