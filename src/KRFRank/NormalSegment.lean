import KRFRank.ClosestPair

/-! # Orthogonality at both ends of a shortest segment -/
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


theorem Closest.endpoint (h : Closest g A B c L)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    (ha : AlongSet g hn A (c 0) (V 0)) (hb : AlongSet g hn B (c L) (V L)) :
    g.inner (c L) (V L) (vel L) = g.inner (c 0) (V 0) (vel 0) := by
  obtain ⟨f,hf,hc,_,hV,hm⟩ := h.variation hs ha hb
  have hh := firstVariation_curveEnergy_freeEndpoints_of_unitSpeed g f L hf h.positive
    (by rw [hc]; exact fun t _ => h.unit t)
  have ha' (t : ℝ) : covDerivAlong (I := I) g c vel t = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g c t
      (h.smooth.contMDiffAt.of_le (by decide)) (h.geodesic t)
  have h₀ := hm.deriv_eq_zero
  rw [hh.deriv] at h₀
  change 2 * ((g.inner (f 0 L) ((centralVariationField (I := I) f : ℝ → E) L)
      (mfderiv Iᵣ I (f 0) L (1:ℝ)) -
    g.inner (f 0 0) ((centralVariationField (I := I) f : ℝ → E) 0)
      (mfderiv Iᵣ I (f 0) 0 (1:ℝ))) -
    ∫ t in (0:ℝ)..L, g.inner (f 0 t) ((centralVariationField (I := I) f : ℝ → E) t)
      (covDerivAlong (I := I) g (f 0) (fun s => mfderiv Iᵣ I (f 0) s (1:ℝ)) t)) = 0 at h₀
  rw [hV,hc] at h₀
  simp only [ha',map_zero,intervalIntegral.integral_zero,sub_zero] at h₀
  linarith only [h₀]

theorem Closest.normal (h : Closest g A B c L)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M))) :
    (AlongSet g hn A (c 0) (V 0) → g.inner (c 0) (V 0) (vel 0) = 0) ∧
    (AlongSet g hn B (c L) (V L) → g.inner (c L) (V L) (vel L) = 0) := by
  have hl := h.positive.ne'
  constructor
  · intro ha
    let W : ∀ t, TangentSpace I (c t) := fun t => (1-t/L) • V t
    have hw : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) :=
      (show ContDiff ℝ ∞ (fun t : ℝ => 1-t/L) by fun_prop).contMDiff.smul_bundle hs
    have ho : W 0 = V 0 := by simp [W]
    have hz : W L = 0 := by simp [W,hl]
    have he := h.endpoint (hn := hn) hw (ho ▸ ha) (by rw [hz]; exact along_zero hn h.right)
    simpa only [ho,hz,map_zero,zero_apply] using he.symm
  intro hb
  let W : ∀ t, TangentSpace I (c t) := fun t => (t/L) • V t
  have hw : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) :=
    (show ContDiff ℝ ∞ (fun t : ℝ => t/L) by fun_prop).contMDiff.smul_bundle hs
  have ho : W L = V L := by simp [W,hl]
  have hz : W 0 = 0 := by simp [W]
  have he := h.endpoint (hn := hn) hw (by rw [hz]; exact along_zero hn h.left) (ho ▸ hb)
  simpa only [ho,hz,map_zero,zero_apply] using he

end AncientKRF.Frankel
end
