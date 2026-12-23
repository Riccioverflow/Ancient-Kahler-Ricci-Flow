import KRFSphere.RayLower
import KRFSphere.Disk

/-! # A maximum principle for Busemann functions on complex disks -/
noncomputable section
open Bundle Manifold Set Function Filter FiberBundle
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

variable [SigmaCompactSpace M] {b : M → ℝ}



def SubharmonicAlong (g : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M)
    (b : M → ℝ) (u : ℂ → M) : Prop :=
  ∀ p : ℂ, (∀ᶠ z in 𝓝 p, z ≠ p → u z ≠ u p) →
    ∀ r : M → ℝ, ContMDiff I₁ Iᵣ ∞ r →
      IsLocalMax (fun z => b (u z) + r (u z)) p →
      levi g J r (u p) (vel u p 1) (vel u p 1) ≤ 0

omit [SigmaCompactSpace M] in
theorem levi_sum (g : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M)
    {f : M → ℝ} (hf : ContMDiff I₁ Iᵣ ∞ f) (hr : ContMDiff I₁ Iᵣ ∞ r)
    (c : ℝ) (x : M) (v : TangentSpace I₁ x) :
    levi g J (fun y => f y + c * r y) x v v =
      levi g J f x v v + c * levi g J r x v v := by
  have h (w : TangentSpace I₁ x) := hessFun_add_mul_add_const g hf hr c 0 x w w
  simp only [add_zero] at h
  rw [levi_apply,h,h,levi_apply,levi_apply]
  ring

theorem lower_test (hk : IsKahler g J) (hu : ∀ z, ComplexAt (D := ℂ) J u z)
    (hi : ∀ᶠ z in 𝓝 p, z ≠ p → u z ≠ u p)
    {s : M → ℝ} {S : Set M} (ho : IsOpen S) (hx : u p ∈ S)
    (hs : ContMDiffOn I₁ Iᵣ ∞ s S) (hl : ∀ x, s x ≤ b x) (he : s (u p) = b (u p))
    (hr : ContMDiff I₁ Iᵣ ∞ r) (hm : IsLocalMax (fun z => b (u z) + r (u z)) p) :
    levi g J s (u p) (vel u p 1) (vel u p 1) +
    levi g J r (u p) (vel u p 1) (vel u p 1) ≤ 0 := by
  obtain ⟨f,hf,h⟩ := exists_smooth_germ ho hx hs
  have h₁ : ContMDiff I₁ Iᵣ ∞ (fun y => f y + 1 * r y) :=
    hf.add (contMDiff_const.mul hr)
  have h₂ : ∀ᶠ z in 𝓝 p, f (u z) + 1 * r (u z) ≤ f (u p) + 1 * r (u p) := by
    filter_upwards [hm,h.comp_tendsto (hu p).regular.continuousAt] with z hz he'
    rw [h.eq_of_nhds,he,show f (u z) = s (u z) from he',one_mul,one_mul]
    exact (add_le_add_left (hl (u z)) _).trans hz
  have h₃ := max_levi hk hu hi h₁ h₂
  rw [levi_sum g J hf hr,one_mul,levi_apply,hessFun_congr g h] at h₃
  exact h₃

end AncientKRF.Sphere.Calculus

namespace AncientKRF.Sphere.Ray
open Geometry Geometry.Metric.TensorInner.Tangent Geometry.Comparison
open Geometry.Exponential.Intrinsic.Geodesic Calculus Dolbeault

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}
open scoped NNReal

theorem subharmonic (hn : IsMetricNorm (I := 𝓘(ℝ,E)) (M := M) g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    {a : ℝ≥0 → M} (ha : Isometry a)
    {u : ℂ → M} (hu : ∀ z, ComplexAt (D := ℂ) J u z) :
    SubharmonicAlong g J (Busemann.Ray.busemann a) u := by
  intro p hi r hr hm
  let x := u p
  let v := vel (E := E) u p 1
  obtain ⟨w,hw,hiso,_,hs⟩ := Busemann.Support.exists_smooth_intrinsic_coray_support g hn a ha x
  have hl : Tendsto (fun L : ℝ => 2 * g.inner x v v / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  obtain ⟨S,ho,hx,hf,hb',he⟩ := hs L hL
  have h := lower_test hk hu hi ho hx hf hb' he hr hm
  have h' := ray_lower hn hk hb hw hiso hL v _ ho hx hf
  rw [neg_div] at h'
  rw [levi_apply] at h
  unfold v x at h' ⊢
  linarith only [h,h']

end AncientKRF.Sphere.Ray
end
