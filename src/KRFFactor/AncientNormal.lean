import KRFFactor.MixedODE
import KRFFactor.FiberRicci
import KRFRank.Gauge

/-! # Orthogonality persists backwards along a compact holomorphic fiber -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

open Sphere
variable [I.Boundaryless] {f : M → ℝ}
open DifferentialGeometry.DifferentialForm (pullback exteriorDerivative_pullback pullback_apply)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {N : Type*} [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [CompactSpace N]
  {a : SmoothRiemannianMetric 𝓘(ℝ,D) N} {A : TangentJ 𝓘(ℝ,D) N}
  {ι : N → M}
local notation "I₂" => 𝓘(ℝ,D)

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {X : Type*} [TopologicalSpace X] [ChartedSpace L X] [IsManifold 𝓘(ℝ,L) ∞ X] [T2Space X]
  {b : SmoothRiemannianMetric 𝓘(ℝ,L) X} {B : TangentJ 𝓘(ℝ,L) X}
  {pr : M → X}

local notation "I₃" => 𝓘(ℝ,L)

open DifferentialGeometry.Geometry.Metric.SolutionBasic DifferentialGeometry.RicciFlow

omit [I.Boundaryless] [CompleteSpace E] in
theorem sharp_preserves (x : M) (S : Submodule ℝ (TangentSpace I x))
    (h : ∀ v ∈ S, ∀ w, (∀ z ∈ S, g.inner x z w = 0) → ricciTensor g x v w = 0)
    (v : TangentSpace I x) (hv : v ∈ S) : ricciSharp g x v ∈ S := by
  obtain ⟨p,hp,q,hq,he⟩ := orthogonal_split g x S (ricciSharp g x v)
  have hz := h v hv q hq
  rw [← inner_ricciSharp,he,map_add,add_apply,hq p hp,zero_add] at hz
  have : q = 0 := by
    by_contra hn
    exact (g.pos x q hn).ne' hz
  rwa [he,this,add_zero]

variable [SigmaCompactSpace M] {F : AncientFlow I M}

omit [I.Boundaryless] in
theorem sharp_past_continuous (F : AncientFlow I M) (x : M) :
    ContinuousOn (fun s : ℝ => ricciSharp (F.S.metric (-s)) x) (Ici 0) := by
  apply (FiberBundle.totalSpaceMk_isInducing (E →L[ℝ] E)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y) x).continuousOn_iff.mpr
  exact F.sharp_smooth.continuousOn.comp
    (f := fun s : ℝ => (-s,x)) (continuous_neg.prodMk continuous_const).continuousOn
    (fun s hs => ⟨mem_Iic.mpr (neg_nonpos.mpr (mem_Ici.mp hs)),mem_univ _⟩)

omit [I.Boundaryless] in
theorem orthogonal_past (F : AncientFlow I M) (x : M) (S : Submodule ℝ (TangentSpace I x))
    (h : ∀ t ≤ 0, ∀ v ∈ S, ∀ w, (∀ z ∈ S, (F.S.metric t).inner x z w = 0) →
      ricciTensor (F.S.metric t) x v w = 0)
    (w : TangentSpace I x) (hw : ∀ v ∈ S, (F.S.metric 0).inner x v w = 0)
    (t : ℝ) (ht : t ≤ 0) : ∀ v ∈ S, (F.S.metric t).inner x v w = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(F.S.metric 0).toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace I x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  let : InnerProductSpace ℝ (TangentSpace I x) := Bundle.instInnerProductSpaceReal x
  let u (s : ℝ) : TangentSpace I x →L[ℝ] ℝ := (F.S.metric (-s)).inner x w
  let A (s : ℝ) := (2:ℝ) • ricciSharp (F.S.metric (-s)) x
  have hs (s : ℝ) (hr : 0 ≤ s) (v : TangentSpace I x) (hv : v ∈ S) : A s v ∈ S :=
    S.smul_mem _ (sharp_preserves x S (h _ (neg_nonpos.mpr hr)) v hv)
  have hd (s : ℝ) (hr : 0 ≤ s) (v : TangentSpace I x) :
      HasDerivWithinAt (fun r => u r v) (u s (A s v)) (Ici 0) s := by
    have he : HasDerivWithinAt (fun r => (F.S.metric r).inner x w v)
        (-2 * ricciTensor (F.S.metric (-s)) x w v) (Iic 0) (-s) := by
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact F.equation _ (neg_nonpos.mpr hr) x w v
    have hp := he.comp s (hasDerivAt_id' s).neg.hasDerivWithinAt
      (fun r hr => mem_Iic.mpr (neg_nonpos.mpr (mem_Ici.mp hr)))
    unfold u A
    rw [smul_apply,map_smul,inner_ricciSharp_right,smul_eq_mul,ricciTensor_symm]
    simpa only [Function.comp_def, mul_neg_one, neg_mul, neg_neg] using hp
  have hz : ∀ v ∈ S, u 0 v = 0 := by
    intro v hv
    unfold u
    rw [neg_zero,(F.S.metric 0).symm,hw v hv]
  intro v hv
  have hh := covector_zero S u A ((continuousOn_const (c := (2:ℝ))).smul (sharp_past_continuous F x)) hs
    hd hz (-t) (neg_nonneg.mpr ht) v hv
  unfold u at hh
  rwa [neg_neg,(F.S.metric t).symm] at hh

theorem FiberData.past (h : FiberData J A B ι pr)
    (hk : ∀ t ≤ 0, IsKahler (F.S.metric t) J)
    (hb : ∀ t ≤ 0, ∀ x, BKAt (F.S.metric t) J x)
    (ha : IsKahler a A) (hx : IsKahler b B)
    (y : N) (w : TangentSpace I (ι y))
    (hw : ∀ u, mfderiv I I₃ pr (ι y) u = 0 → (F.S.metric 0).inner (ι y) u w = 0)
    (t : ℝ) (ht : t ≤ 0) (u : TangentSpace I (ι y)) (hu : mfderiv I I₃ pr (ι y) u = 0) :
    (F.S.metric t).inner (ι y) u w = 0 :=
  orthogonal_past F _ (mfderiv I I₃ pr (ι y)).ker
    (fun s hs => h.mixed (hk s hs) (hb s hs) ha hx y) w hw t ht u hu

end AncientKRF.Factor
end
