import KRFRank.ImmersedDisk
import KRFRank.LocalSphere

/-! # No compact set swept out by immersed complex curves under strict bisectional curvature -/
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "I₁" => 𝓘(ℝ,E)

open Calculus

section
variable {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

theorem null_at_disk_max (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    {a : ℝ≥0 → M} (ha : Isometry a)
    {K : Set M} (hK : DiskCovered J K)
    {x : M} (hx : x ∈ K) (hm : IsMaxOn (Busemann.Ray.busemann a) (K) x) :
    RealNullRay g J x := by
  let b := Busemann.Ray.busemann a
  obtain ⟨v,hv,ht⟩ := DiskCovered.contact hk hK hx hm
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

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

theorem null_of_compact_disks (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hn : ¬ CompactSpace M)
    {K : Set M} (hK : DiskCovered J K) (hcomp : IsCompact K) (h₀ : K.Nonempty) :
    ∃ x ∈ K, RealNullRay g J x := by
  let : NoncompactSpace M := not_compactSpace_iff.mp hn
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₁ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle I₁ M) := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I₁ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₁ M
  let m : MetricSpace M := HopfRinow.riemMetricSpace (I := I₁) (M := M)
  let : MetricSpace M := m
  let : PseudoMetricSpace M := m.toPseudoMetricSpace
  let : PseudoEMetricSpace M := m.toPseudoEMetricSpace
  let : UniformSpace M := m.toUniformSpace
  let : IsRiemannianManifold I₁ M := ⟨fun _ _ => rfl⟩
  let : @CompleteSpace M m.toUniformSpace := hc.complete
  have hE : IsMetricNorm (I := I₁) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  obtain ⟨p,hp⟩ := h₀
  obtain ⟨a,ha,_⟩ := HopfRinow.exists_isometric_ray g hE p
  have hbc : Continuous (Busemann.Ray.busemann a) :=
    (Busemann.Ray.lipschitzWith_busemann ha).continuous
  obtain ⟨x,hx,h⟩ := hcomp.exists_isMaxOn ⟨p,hp⟩ hbc.continuousOn
  exact ⟨x,hx,null_at_disk_max hE hk hb ha hK hx h⟩

theorem no_compact_disks (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hn : ¬ CompactSpace M)
    (hs : TwoPlanes.StrictBK g J) {K : Set M} (hK : DiskCovered J K) (hcomp : IsCompact K) :
    ¬ K.Nonempty := by
  intro h₀
  obtain ⟨x,_,hr⟩ := null_of_compact_disks hc hk hb hn hK hcomp h₀
  obtain ⟨u,v,hg,hv,_,_,he,_⟩ := hr.bisectional
  have hu : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hg
    exact zero_ne_one hg
  exact (hs x u v hu hv).ne' he

end AncientKRF.Sphere.Ray
end
