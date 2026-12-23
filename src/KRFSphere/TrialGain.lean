import KRFSphere.RayPair
import KRFSphere.Opposite

/-! # Opposite changes of weight in two parallel fields -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

variable {c : ℝ → M} {V : ∀ t, TangentSpace I (c t)} {J : TangentJ I M}


omit [RiemannianBundle (fun x : M => TangentSpace I x)] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem trial_value (g : SmoothRiemannianMetric I M)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    {t : ℝ} (hp : covDerivAlong (I := I) g c V t = 0)
    {ψ : ℝ → ℝ} (hsψ : ContDiff ℝ ∞ ψ) (ε L : ℝ) :
    indexFormIntegrand (I := I) g c (fun s => (1-s/L+ε*ψ s) • V s)
      (fun s => (1-s/L+ε*ψ s) • V s) t =
        (-(1 / L)+ε*deriv ψ t)^2 * g.inner (c t) (V t) (V t) +
          (1-t/L+ε*ψ t)^2 * indexFormIntegrand (I := I) g c V V t := by
  have hd := (contMDiffAt_tangentField_iff (V := V) |>.mp (hs t)).2.differentiableAt (by simp)
  have hr : HasDerivAt (fun s : ℝ => 1-s/L+ε*ψ s) (-(1/L)+ε*deriv ψ t) t :=
    (((hasDerivAt_id' t).div_const L).const_sub 1).add
      (((hsψ.differentiable (by simp) t).hasDerivAt).const_mul ε)
  have h := covDerivAlong_smulFun g c _ V t hr.differentiableAt hd
  rw [hr.deriv,hp,smul_zero,add_zero] at h
  unfold indexFormIntegrand
  simp only [h,hp,map_zero,map_smul,smul_apply,smul_eq_mul]
  ring

theorem gain_bound (hn : IsMetricNorm (I := I) (M := M) g)
    (hc : IsGeodesic (I := I) g c)
    (hu : ∀ t, g.inner (c t) (mfderiv Iᵣ I c t (1:ℝ)) (mfderiv Iᵣ I c t (1:ℝ)) = 1)
    {L : ℝ} (hl : 0 < L) (hd : dist (c 0) (c L) = L)
    {W : ∀ t, TangentSpace I (c t)}
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    (hp : ∀ t : ℝ, 0 ≤ t → covDerivAlong (I := I) g c V t = 0)
    (hv : ∀ t : ℝ, 0 ≤ t → g.inner (c t) (V t) (V t) = g.inner (c 0) (V 0) (V 0))
    (hs' : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)))
    (hp' : ∀ t : ℝ, 0 ≤ t → covDerivAlong (I := I) g c W t = 0)
    (hv' : ∀ t : ℝ, 0 ≤ t → g.inner (c t) (W t) (W t) = g.inner (c 0) (V 0) (V 0))
    (A : ℝ) {S : Set M} (ho : IsOpen S) (hx : c 0 ∈ S)
    (hr : ContMDiffOn I Iᵣ ∞ (fun y => A - dist y (c L)) S)
    (ht : hessFun g (fun y => A - dist y (c L)) (c 0) (V 0) (V 0) +
      hessFun g (fun y => A - dist y (c L)) (c 0) (W 0) (W 0) ≤ 0)
    (hk : ∀ t, 0 ≤ t → 0 ≤ -indexFormIntegrand (I := I) g c V V t +
      -indexFormIntegrand (I := I) g c W W t)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0) (he : ψ L = 0) (ε : ℝ) :
    (∫ t in (0:ℝ)..L, gain (fun s => -indexFormIntegrand (I := I) g c V V s)
      ψ (g.inner (c 0) (V 0) (V 0)) ε L t) ≤ 2*g.inner (c 0) (V 0) (V 0)/L := by
  let Y := fun s : ℝ => (1-s/L+ε*ψ s) • V s
  let Z := fun s : ℝ => (1-s/L+(-ε)*ψ s) • W s
  have hrw (r : ℝ) : ContMDiff Iᵣ Iᵣ ∞ (fun s : ℝ => 1-s/L+r*ψ s) :=
    ContDiff.contMDiff (by fun_prop)
  have hy : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,Y t⟩ : TangentBundle I M)) :=
    (hrw ε).smul_bundle hs
  have hz' : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,Z t⟩ : TangentBundle I M)) :=
    (hrw (-ε)).smul_bundle hs'
  have h₁ := index_bound hn hc hu hl hd hy (by simp [Y,he,hl.ne']) A ho hx hr
  have h₂ := index_bound hn hc hu hl hd hz' (by simp [Z,he,hl.ne']) A ho hx hr
  rw [show Y 0 = V 0 by simp [Y,hz]] at h₁
  rw [show Z 0 = W 0 by simp [Z,hz]] at h₂
  let B := g.inner (c 0) (V 0) (V 0)
  let K := fun t => -indexFormIntegrand (I := I) g c V V t
  have hi := (continuous_index hn hy L).intervalIntegrable_of_Icc (μ := volume) hl.le
  have hj := (continuous_index hn hz' L).intervalIntegrable_of_Icc (μ := volume) hl.le
  have hg : IntervalIntegrable (gain K ψ B ε L) volume 0 L :=
    (continuous_gain (continuous_index hn hs L).neg hψ B ε).intervalIntegrable_of_Icc hl.le
  have hh : indexForm (I := I) g c 0 L Y Y + indexForm (I := I) g c 0 L Z Z +
      (∫ t in (0:ℝ)..L, gain K ψ B ε L t) ≤ 2*B/L := by
    unfold indexForm
    rw [← intervalIntegral.integral_add hi hj,← intervalIntegral.integral_add (hi.add hj) hg]
    calc
      _ ≤ ∫ _ in (0:ℝ)..L, 2*(1/L)^2*B := by
        apply intervalIntegral.integral_mono_on hl.le ((hi.add hj).add hg) intervalIntegrable_const
        intro t h
        unfold Y Z
        rw [trial_value g hs (hp t h.1) hψ ε L,trial_value g hs' (hp' t h.1) hψ (-ε) L,
          hv t h.1,hv' t h.1]
        unfold gain K B
        have h₃ := mul_nonneg (sq_nonneg (1-t/L-ε*ψ t)) (hk t h.1)
        linarith only [h₃]
      _ = _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        field_simp
        ring
  change (∫ t in (0:ℝ)..L, gain K ψ B ε L t) ≤ 2*B/L
  linarith only [hh,h₁,h₂,ht]

end AncientKRF.Sphere.Ray
end
