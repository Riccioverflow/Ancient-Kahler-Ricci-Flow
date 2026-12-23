import KRFSphere.RayPair
import KRFRank.FastSlice

/-! # Variations between nearest points of two sets -/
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

namespace AncientKRF.Frankel
open Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative


variable {c : ℝ → M} {L : ℝ} {V : ∀ t, TangentSpace I (c t)} {J : TangentJ I M}
  {hn : IsMetricNorm (I := I) (M := M) g} {A B : Set M}
local notation "vel" => fun t : ℝ => mfderiv Iᵣ I c t (1:ℝ)

def AlongSet (g : SmoothRiemannianMetric I M) (hn : IsMetricNorm (I := I) (M := M) g)
    (A : Set M) (x : M) (v : TangentSpace I x) : Prop :=
  ∀ᶠ s in 𝓝 (0 : ℝ), intrinsicGeodesic g hn x v s ∈ A

structure Closest (g : SmoothRiemannianMetric I M) (A B : Set M) (c : ℝ → M) (L : ℝ) : Prop where
  left : c 0 ∈ A
  right : c L ∈ B
  positive : 0 < L
  smooth : ContMDiff Iᵣ I ∞ c
  geodesic : IsGeodesic (I := I) g c
  unit : ∀ t, g.inner (c t) (mfderiv Iᵣ I c t (1:ℝ)) (mfderiv Iᵣ I c t (1:ℝ)) = 1
  shortest : ∀ x ∈ A, ∀ y ∈ B, L ≤ dist x y

theorem along_zero {x : M} (hn : IsMetricNorm (I := I) (M := M) g)
    (hx : x ∈ A) : AlongSet g hn A x 0 := by
  apply Eventually.of_forall
  intro s
  rw [← intrinsicGeodesic_smul,smul_zero]
  have h := intrinsicGeodesic_smul g hn x 0 0
  rw [smul_zero,intrinsicGeodesic_zero] at h
  rwa [h]

theorem Closest.variation (h : Closest g A B c L)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    (ha : AlongSet g hn A (c 0) (V 0)) (hb : AlongSet g hn B (c L) (V L)) :
    ∃ f : ℝ → ℝ → M, Coordinates.IsSmoothVariation (I := I) f ∧ f 0 = c ∧
      (∀ t, (fun s => f s t) = intrinsicGeodesic g hn (c t) (V t)) ∧
      @Eq (ℝ → E) (centralVariationField (I := I) f) V ∧
      IsLocalMin (fun s => curveEnergy (I := I) g (f s) 0 L) 0 := by
  obtain ⟨f,hf,hc,_,hgeo,hV⟩ := trial hn hs
  refine ⟨f,hf,hc,hgeo,hV,?_⟩
  have hz : halfEnergy g f L 0 = L / 2 := by
    apply halfEnergy_zero_eq g f L h.positive.le
    rw [hc]
    exact fun t _ => h.unit t
  unfold AlongSet at ha hb
  rw [← hgeo 0] at ha
  rw [← hgeo L] at hb
  filter_upwards [ha,hb] with s h₁ h₂
  have hd := (h.shortest _ h₁ _ h₂).trans (Sphere.Ray.dist_le hn h.positive hf s)
  change curveEnergy (I := I) g (f 0) 0 L ≤ curveEnergy (I := I) g (f s) 0 L
  unfold halfEnergy at hz hd
  linarith only [hz,hd]

theorem Closest.index_nonneg (h : Closest g A B c L)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    (ha : AlongSet g hn A (c 0) (V 0)) (hb : AlongSet g hn B (c L) (V L)) :
    0 ≤ indexForm (I := I) g c 0 L V V := by
  obtain ⟨f,hf,hc,hgeo,hV,hm⟩ := h.variation hs ha hb
  have he (t : ℝ) : HasGeodesicEquationAt (I := I) g (fun s => f s t) 0 := by
    rw [hgeo]
    exact intrinsicGeodesic_isGeodesic g hn _ _ _
  have h₂ := secondVariation_curveEnergy_geodesicEndpoints g f L hf h.positive
    (hc ▸ h.geodesic.isGeodesicOn _) (he 0) (he L)
  change HasDerivAt _ (2 * indexForm (I := I) g (f 0) 0 L
    (centralVariationField (I := I) f : ℝ → E) (centralVariationField (I := I) f : ℝ → E)) 0 at h₂
  have hi := second_derivative_nonneg_of_isLocalMin hm
    (fun s => (curveEnergy_hasDerivAt (I := I) g f hf 0 L s).differentiableAt)
  rw [h₂.deriv,hV,hc] at hi
  linarith only [hi]

end AncientKRF.Frankel
end
