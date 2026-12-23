import KRFRank.ClosestTransport

/-! # Parallel fields modified by an affine multiple of the velocity -/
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



open Construction Soliton

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle fun x : M => TangentSpace I x] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace I x] in
theorem Closest.slanted (h : Closest g A B c L) (u : TangentSpace I (c 0)) (a : ℝ) :
    ∃ Z : ∀ t, TangentSpace I (c t), Z 0 = u ∧ Z L = h.pmove u + (a*L) • vel L ∧
      ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,Z t⟩ : TangentBundle I M)) ∧
      (∀ t ∈ Icc (0:ℝ) L, covDerivAlong (I := I) g c Z t = a • vel t) ∧
      (g.inner (c L) (Z L) (vel L) - g.inner (c 0) (Z 0) (vel 0) = a*L) ∧
      ∀ t ∈ Icc (0:ℝ) L, g.inner (c t) (Z t) (Z t) =
        g.inner (c 0) u u + 2*a*g.inner (c 0) u (vel 0)*t + a^2*t^2 := by
  obtain ⟨V,h₀,hL,hs,hp,hv,hend⟩ := h.field u
  let W : ∀ t, TangentSpace I (c t) := fun t => (a*t) • vel t
  have hw : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) := by
    have hx : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,vel t⟩ : TangentBundle I M)) :=
      fun _ => h.smooth.contMDiffAt.velocityLift (m := ∞) (by simp)
    exact (show ContDiff ℝ ∞ (fun t : ℝ => a*t) by fun_prop).contMDiff.smul_bundle hx
  have hf : ParallelSegment g c V L := fun t ht =>
    ⟨((contMDiffAt_tangentField_iff (V := V)).mp (hs t)).2.differentiableAt
      (by simp),hp t ht.1⟩
  have hd (t : ℝ) := velocity_stationary h.smooth h.geodesic t
  refine ⟨fun t => V t + W t,by simp [W,h₀],by simp only [W,hL],hs.add_bundle hw,?_,?_,?_⟩
  · intro t ht
    have hx := ((contMDiffAt_tangentField_iff (V := W)).mp (hw t)).2.differentiableAt
      (by simp)
    have hk : HasDerivAt (fun t => a*t) a t := by
      simpa using (hasDerivAt_id' t).const_mul a
    rw [covDerivAlong_add g c V W t (hf t ht).1 hx,hp t ht.1,zero_add]
    unfold W
    rw [covDerivAlong_smulFun g c (fun t => a*t) vel t hk.differentiableAt
      (hd t).1,hk.deriv,(hd t).2,smul_zero,add_zero]
  · simp only [W,mul_zero,zero_smul,add_zero,map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul,hend,h.unit]
    ring
  intro t ht
  have hei : g.inner (c t) (V t) (vel t) = g.inner (c 0) u (vel 0) := by
    rw [← h₀]
    exact hf.inner (fun s _ => hd s) h.smooth ht
  simp only [W,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    g.symm (c t) (vel t) (V t),hei,h.unit,hv t ht.1]
  ring


end AncientKRF.Frankel
end
