import KRFSphere.Disk
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CorayGradient

/-! # Simultaneous first and second order tangency for smooth supports -/
noncomputable section
open Bundle Manifold Set ContinuousAlternatingMap Function Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative exteriorDerivative_apply
  exteriorDerivative_localRepresentation localRep_contDiffOn)
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {u : ℂ → M} {p : ℂ} {r : M → ℝ}

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open Parallel Dolbeault
variable [FiniteDimensional ℝ E] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

open DifferentialGeometry.Geometry.Operator

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]
  {U : TangentJ 𝓘(ℝ,D) Y} {f : Y → M}
local notation "I₂" => 𝓘(ℝ,D)




omit [T2Space M] in
theorem first_contact (g : SmoothRiemannianMetric I₁ M) (hu : ComplexAt (D := ℂ) J u p)
    (hr : MDifferentiableAt I₁ Iᵣ r (u p)) (hm : IsLocalMax (r ∘ u) p)
    (v : ℂ) : g.inner (u p) (gradientFun g r (u p)) (vel u p v) = 0 := by
  rw [inner_gradientFun]
  have hd := mfderiv_comp_apply p hr (hu.regular.mdifferentiableAt (by decide)) v
  rw [mfderiv_eq_fderiv,hm.fderiv_eq_zero] at hd
  exact hd.symm

variable [SigmaCompactSpace M]

omit [IsManifold I₂ ∞ Y] in
theorem normal_contact_at (hk : IsKahler g J) (C : TwoCharts U)
    (hf : ComplexEmbedding (D := D) J f) {b : M → ℝ}
    {x : M} (hx : x ∈ range f) (h : IsMaxOn b (range f) x) :
    ∃ v : TangentSpace I₁ x, v ≠ 0 ∧
      ∀ (r : M → ℝ) (S : Set M), IsOpen S → x ∈ S → ContMDiffOn I₁ Iᵣ ∞ r S →
        (∀ y, r y ≤ b y) → r x = b x →
          levi g J r x v v ≤ 0 ∧ g.inner x (gradientFun g r x) v = 0 ∧
          g.inner x (gradientFun g r x) (J x v) = 0 := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨a,p,hp,ha,hu,hi⟩ := disk C hf y
  rw [← hp]
  refine ⟨vel a p 1,?_,?_⟩
  · have hinj : Injective (vel (E := E) a p) := (hu p).injective
    exact fun he => one_ne_zero (hinj (he.trans (_root_.map_zero _).symm))
  intro r S ho hs hr hl he
  have hm : IsLocalMax (r ∘ a) p := by
    filter_upwards with z
    change r (a z) ≤ r (a p)
    rw [he,hp]
    exact (hl _).trans (h (ha (mem_range_self _)))
  have hd := (hr.contMDiffAt (ho.mem_nhds hs)).mdifferentiableAt (by decide)
  refine ⟨max_levi_on hk hu hi ho hs hr hm,first_contact g (hu p) hd hm 1,?_⟩
  obtain ⟨w,hw⟩ := (hu p).invariant (1:ℂ)
  rw [← show vel a p w = J (a p) (vel a p 1) from hw]
  exact first_contact g (hu p) hd hm w

omit [IsManifold I₂ ∞ Y] in
/-- At a maximum of any continuous function on the image there is a single
nonzero direction testing all its smooth lower supports simultaneously. -/
theorem normal_contact [CompactSpace Y] (hk : IsKahler g J) (C : TwoCharts U)
    (hf : ComplexEmbedding (D := D) J f) {b : M → ℝ} (hb : Continuous b) :
    ∃ x ∈ range f, ∃ v : TangentSpace I₁ x, v ≠ 0 ∧
      ∀ (r : M → ℝ) (S : Set M), IsOpen S → x ∈ S → ContMDiffOn I₁ Iᵣ ∞ r S →
        (∀ y, r y ≤ b y) → r x = b x →
          levi g J r x v v ≤ 0 ∧ g.inner x (gradientFun g r x) v = 0 ∧
          g.inner x (gradientFun g r x) (J x v) = 0 := by
  obtain ⟨x,hx,h⟩ := (isCompact_range hf.embedding.continuous).exists_isMaxOn
    (show (range f).Nonempty from ⟨_,mem_range_self (f := f) (C.a 0)⟩) hb.continuousOn
  exact ⟨x,hx,normal_contact_at hk C hf hx h⟩

end AncientKRF.Sphere.Calculus
end
