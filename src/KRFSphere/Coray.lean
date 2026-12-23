import KRFSphere.RayNull
import KRFSphere.FieldMixed
import KRFSphere.NormalContact
import DifferentialGeometry.Geometry.Comparison.HopfRinow.MinimizingRay
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

/-! # Orthogonal bisectional curvature vanishes on a coray from a complex sphere -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential.Intrinsic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Dolbeault
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [CompactSpace Y]
  {U : TangentJ 𝓘(ℝ,D) Y}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "I₁" => 𝓘(ℝ,E)

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A ray carrying a nonzero parallel field in a complex direction
orthogonal to its initial velocity, with zero bisectional curvature. -/
def RayWith (g : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M) (x : M)
    (P : ∀ y : M, TangentSpace I₁ y → TangentSpace I₁ y → Prop) : Prop :=
  ∃ u v : TangentSpace I₁ x, g.inner x u u = 1 ∧ v ≠ 0 ∧ g.inner x u v = 0 ∧
    g.inner x u (J x v) = 0 ∧ P x u v ∧
    ∃ c : ℝ → M, c 0 = x ∧ ContMDiff Iᵣ I₁ ∞ c ∧ IsGeodesic g c ∧
      (mfderiv Iᵣ I₁ c 0 (1:ℝ) : E) = (u:E) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (riemannianEDistOf g (c s) (c t)).toReal = |s-t|) ∧
      ∃ V : ∀ t, TangentSpace I₁ (c t), (V 0 : E) = (v:E) ∧
        ContMDiff Iᵣ (I₁).tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I₁ M)) ∧
        ∀ t : ℝ, 0 ≤ t → covDerivAlong g c V t = 0 ∧
          g.inner (c t) (V t) (V t) = g.inner x v v ∧
          P (c t) (mfderiv Iᵣ I₁ c t (1:ℝ)) (V t)

def BisectionalNullRay (g : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M) (x : M) : Prop :=
  RayWith g J x fun y u v => bisec (paperRm g y) (J y) u v = 0

def RealNullRay (g : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M) (x : M) : Prop :=
  RayWith g J x fun y => RealNull (paperRm g y) (J y)

omit [NeZero (Module.finrank ℝ E)] in
theorem RealNullRay.bisectional {g : SmoothRiemannianMetric I₁ M} {J : TangentJ I₁ M}
    {x : M} (h : RealNullRay g J x) : BisectionalNullRay g J x := by
  obtain ⟨u,v,hu,hv,ho,ho',hb,c,hc,hs,hg,hd,hi,V,hV,hV',hp⟩ := h
  refine ⟨u,v,hu,hv,ho,ho',hb.1,c,hc,hs,hg,hd,hi,V,hV,hV',?_⟩
  intro t ht
  obtain ⟨he,hn,hz⟩ := hp t ht
  exact ⟨he,hn,hz.1⟩

end

variable {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

omit [CompactSpace Y] in
theorem real_from_busemann_at (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    {a : ℝ≥0 → M} (ha : Isometry a)
    (C : TwoCharts U) {f : Y → M} (hf : ComplexEmbedding (D := D) J f)
    {x : M} (hx : x ∈ range f) (hm : IsMaxOn (Busemann.Ray.busemann a) (range f) x) :
    RealNullRay g J x := by
  let b := Busemann.Ray.busemann a
  obtain ⟨v,hv,ht⟩ := Calculus.normal_contact_at hk C hf hx hm
  obtain ⟨u,hu,hiso,_,hs⟩ := Busemann.Support.exists_smooth_intrinsic_coray_support g hn a ha x
  let c := intrinsicGeodesic g hn x u
  have h₀ : c 0 = x := intrinsicGeodesic_zero g hn _ _
  have hv₀ : (mfderiv Iᵣ I₁ c 0 (1:ℝ) : E) = (u:E) := intrinsicGeodesic_mfderiv_zero g hn _ _
  have hc : ContMDiff Iᵣ I₁ ∞ c := intrinsicGeodesic_contMDiff g hn _ _
  have hg : IsGeodesic g c := intrinsicGeodesic_isGeodesic g hn _ _
  have hdist (s t : ℝ) (h₁ : 0 ≤ s) (h₂ : 0 ≤ t) : dist (c s) (c t) = |s-t| :=
    hiso.dist_eq ⟨s,h₁⟩ ⟨t,h₂⟩
  have hunit (t : ℝ) : g.inner (c t) (mfderiv Iᵣ I₁ c t (1:ℝ)) (mfderiv Iᵣ I₁ c t (1:ℝ)) = 1 :=
    (Exponential.intrinsicGeodesic_speedSq_eq g hn x u t).trans hu
  have hd (L : ℝ) (h : 0 < L) : dist (c 0) (c L) = L := by
    rw [hdist 0 L le_rfl h.le,zero_sub,abs_neg,abs_of_pos h]
  have hp (L : ℝ) (hL : 0 < L) : ∃ A : ℝ, ∃ S : Set M,
      IsOpen S ∧ c 0 ∈ S ∧ ContMDiffOn I₁ Iᵣ ∞ (fun y => A - dist y (c L)) S ∧
      hessFun g (fun y => A - dist y (c L)) (c 0) (v:E) (v:E) +
        hessFun g (fun y => A - dist y (c L)) (c 0) (J (c 0) (v:E)) (J (c 0) (v:E)) ≤ 0 := by
    obtain ⟨S,ho,hx',hr,hl,he⟩ := hs L hL
    rw [h₀]
    exact ⟨b x + L,S,ho,hx',hr,(ht _ _ ho hx' hr hl he).1⟩
  obtain ⟨V,hV,hVs,hVp,hVv,hVk⟩ := parallel_null hn hk hb hc hg hunit hd (v:E) hp
  have hVm := field_mixed hn hk hb hg hunit hd hVs hVp (by rwa [hV]) (by rwa [hV]) hVk
  obtain ⟨S,ho,hx',hr,hl,he⟩ := hs 1 one_pos
  have horth := (ht _ _ ho hx' hr hl he).2
  rw [Busemann.Ray.gradient_intrinsic_ray_distance_support g hn _ _ hu hiso _ _ one_pos] at horth
  refine ⟨u,v,hu,hv,horth.1,horth.2,?_,c,h₀,hc,hg,hv₀,?_,V,hV,hVs,?_⟩
  · have h := hVm 0 le_rfl
    rw [hV,hv₀,h₀] at h
    exact h
  · intro s t hs' ht'
    rw [riemannianEDistOf_eq_riemannianEDist g hn,← IsRiemannianManifold.out,
      edist_dist,ENNReal.toReal_ofReal dist_nonneg,hdist _ _ hs' ht']
  intro t h
  refine ⟨hVp t h,?_,hVm t h⟩
  rw [hVv t h,h₀]

omit [CompactSpace Y] in
theorem from_busemann_at (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    {a : ℝ≥0 → M} (ha : Isometry a)
    (C : TwoCharts U) {f : Y → M} (hf : ComplexEmbedding (D := D) J f)
    {x : M} (hx : x ∈ range f) (hm : IsMaxOn (Busemann.Ray.busemann a) (range f) x) :
    BisectionalNullRay g J x := by
  exact (real_from_busemann_at hn hk hb ha C hf hx hm).bisectional

theorem from_busemann (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    {a : ℝ≥0 → M} (ha : Isometry a)
    (C : TwoCharts U) {f : Y → M} (hf : ComplexEmbedding (D := D) J f) :
    ∃ x ∈ range f, BisectionalNullRay g J x := by
  let b := Busemann.Ray.busemann a
  have hbc : Continuous b := (Busemann.Ray.lipschitzWith_busemann ha).continuous
  obtain ⟨x,hx,h⟩ := (isCompact_range hf.embedding.continuous).exists_isMaxOn
    (show (range f).Nonempty from ⟨_,mem_range_self (f := f) (C.a 0)⟩) hbc.continuousOn
  exact ⟨x,hx,from_busemann_at hn hk hb ha C hf hx h⟩

end AncientKRF.Sphere.Ray
end
