import KRFRank.SlantedField
import KRFRank.SlantedPair
import KRFRank.QuadraticIntegral

/-! # A quantitative Levi bound on endpoint data -/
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



variable {P Q : M → ℝ} {b : ℝ}

theorem Closest.levi_bound (h : Closest g A B c L) (hk : IsKahler g J)
    (hb : 0 < b) (hr : LowerBK g J b)
    (hm : IsLocalMin (logCost P Q) (c 0,c L)) (hp : Regular hn P) (hq : Regular hn Q)
    (u : TangentSpace I (c 0)) (w : TangentSpace I (c L)) (a : ℝ)
    (hw : w = h.pmove u + (a*L) • vel L) :
    b/3 * (g.inner (c 0) u u + g.inner (c L) w w) ≤
      levi hn J P (c 0) u + levi hn J Q (c L) w := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  obtain ⟨Z,h₀,hL,hs,hp',hd,hz⟩ := h.slanted u a
  rw [← hw] at hL
  let W := fun t => J (c t) (Z t)
  have hs' : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) :=
    fun t => (Cover.rotate_along hk Z t (hs t)).1
  let i := fun t => indexFormIntegrand (I := I) g c Z Z t +
    indexFormIntegrand (I := I) g c W W t
  let r := g.inner (c 0) u u
  let s := g.inner (c 0) u (vel 0)
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) L) :
      i t ≤ 2*a^2 - b*(r + 2*a*s*t + a^2*t^2) := by
    unfold i W r s
    rw [pair_density h hk hs (hp' t ht),← hz t ht]
    exact sub_le_sub_left (hr _ _ _ (h.unit t)) _
  have hn' : 0 ≤ 4*r + 4*a*s*L + a^2*L^2 := by
    have ht : L/2 ∈ Icc (0:ℝ) L := by constructor <;> linarith only [h.positive]
    have hy : 0 ≤ g.inner (c (L/2)) (Z (L/2)) (Z (L/2)) := by
      by_cases hx : Z (L/2) = 0
      · simp [hx]
      exact (g.pos _ _ hx).le
    rw [hz _ ht] at hy
    unfold r s
    linarith only [hy]
  have h₁ := continuous_index hn hs L
  have h₂ := continuous_index hn hs' L
  have hf := quadratic_bound h.positive hb (h₁.add h₂) hi hn'
  have hx := hz L (right_mem_Icc.mpr h.positive.le)
  rw [hL] at hx
  unfold r s at hf
  simp only [Pi.add_apply] at hf
  rw [← hx,intervalIntegral.integral_add (h₁.intervalIntegrable_of_Icc h.positive.le)
    (h₂.intervalIntegrable_of_Icc h.positive.le)] at hf
  have hh := h.log_pair hk hm hp hq hs
  rw [hd,h₀,hL] at hh
  unfold indexForm at hh
  unfold W at hf
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.positive)
  linarith only [hh,mul_le_mul_of_nonneg_left hf h.positive.le]


end AncientKRF.Frankel
end
