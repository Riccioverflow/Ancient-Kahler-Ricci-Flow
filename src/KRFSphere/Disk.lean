import KRFSphere.MaxLevi
import KRFSphere.EmbeddedGraph

/-! # Complex disks in an embedded sphere and the local maximum principle -/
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


omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I₁ ∞ M] [IsManifold I₂ ∞ Y] in
theorem disk (C : TwoCharts U) (hf : ComplexEmbedding (D := D) J f) (y : Y) :
    ∃ (a : ℂ → M) (z : ℂ), a z = f y ∧ range a ⊆ range f ∧
      (∀ w, ComplexAt (D := ℂ) J a w) ∧ ∀ᶠ w in 𝓝 z, w ≠ z → a w ≠ a z := by
  obtain ⟨b,z,hb,he⟩ : ∃ (b : ℂ → Y) (z : ℂ), (∀ w, IsLocalDiffeomorphAt I₀ I₂ ∞ b w) ∧
      b z = y := by
    obtain ⟨q,rfl⟩ := C.e.surjective y
    induction q using OnePoint.rec with
    | coe q => exact ⟨C.a,q,C.da,C.coe q⟩
    | infty => exact ⟨C.b,0,C.db,C.pole⟩
  refine ⟨f ∘ b,z,congrArg f he,range_comp_subset_range _ _,?_,?_⟩
  · intro w
    have ha := hf.complex (b w)
    have hd := (hb w).contMDiffAt
    have h := mfderiv_comp w (ha.regular.mdifferentiableAt (by decide))
      (hd.mdifferentiableAt (by decide))
    let L := (hb w).mfderivToContinuousLinearEquiv (by decide)
    refine ⟨ha.regular.comp w (hd.of_le (by decide)),?_,?_⟩
    · rw [h]
      exact ha.injective.comp L.injective
    intro v
    obtain ⟨a,ha'⟩ := ha.invariant (L v)
    obtain ⟨s,hs⟩ := L.surjective a
    refine ⟨s,?_⟩
    rw [h]
    exact (congrArg (mfderiv I₂ I₁ f (b w)) hs).trans ha'
  filter_upwards [(hb z).localInverse.open_target.mem_nhds (hb z).localInverse_mem_target]
    with w hw hn heq
  apply hn
  rw [← (hb z).localInverse_left_inv hw,hf.embedding.injective heq,
    (hb z).localInverse_left_inv (hb z).localInverse_mem_target]

variable [SigmaCompactSpace M]

theorem max_levi_on (hk : IsKahler g J) (hu : ∀ z, ComplexAt (D := ℂ) J u z)
    (hi : ∀ᶠ z in 𝓝 p, z ≠ p → u z ≠ u p)
    {S : Set M} (ho : IsOpen S) (hp : u p ∈ S) (hr : ContMDiffOn I₁ Iᵣ ∞ r S)
    (hm : ∀ᶠ z in 𝓝 p, r (u z) ≤ r (u p)) :
    levi g J r (u p) (vel u p 1) (vel u p 1) ≤ 0 := by
  obtain ⟨s,hs,he⟩ := exists_smooth_germ ho hp hr
  have h : ∀ᶠ z in 𝓝 p, s (u z) ≤ s (u p) := by
    filter_upwards [hm,he.comp_tendsto (hu p).regular.continuousAt] with z hz heq
    rw [he.eq_of_nhds,show s (u z) = r (u z) from heq]
    exact hz
  have hf := max_levi hk hu hi hs h
  rw [levi_apply,hessFun_congr g he] at hf
  exact hf

omit [IsManifold I₂ ∞ Y] in
/-- At a maximum of any continuous function on the image there is a single
nonzero direction testing all its smooth lower supports simultaneously. -/
theorem contact [CompactSpace Y] (hk : IsKahler g J) (C : TwoCharts U)
    (hf : ComplexEmbedding (D := D) J f) {b : M → ℝ} (hb : Continuous b) :
    ∃ x ∈ range f, ∃ v : TangentSpace I₁ x, v ≠ 0 ∧
      ∀ (r : M → ℝ) (S : Set M), IsOpen S → x ∈ S → ContMDiffOn I₁ Iᵣ ∞ r S →
        (∀ y, r y ≤ b y) → r x = b x → levi g J r x v v ≤ 0 := by
  obtain ⟨x,hx,h⟩ := (isCompact_range hf.embedding.continuous).exists_isMaxOn
    (show (range f).Nonempty from ⟨_,mem_range_self (f := f) (C.a 0)⟩) hb.continuousOn
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨a,p,hp,ha,hu,hi⟩ := disk C hf y
  refine ⟨a p,ha (mem_range_self _),vel a p 1,?_,?_⟩
  · have hinj : Injective (vel (E := E) a p) := (hu p).injective
    exact fun he => one_ne_zero (hinj (he.trans (_root_.map_zero _).symm))
  intro r S ho hs hr hl he
  apply max_levi_on hk hu hi ho hs hr
  filter_upwards with z
  rw [he,hp]
  exact (hl _).trans (h (ha (mem_range_self _)))

end AncientKRF.Sphere.Calculus
end
