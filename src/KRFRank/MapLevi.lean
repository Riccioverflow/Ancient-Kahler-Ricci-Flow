import KRFRank.MapComplex
import KRFRank.MapAcceleration
import KRFRank.LogVariation

/-! # Pulling the Levi form of a Hamiltonian back by a holomorphic map -/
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

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Sphere.Dolbeault Frankel
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative



variable {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {hn : IsMetricNorm (I := 𝓘(ℝ,E)) (M := M) g} {i : M → M} {x : M}
local notation "I₁" => 𝓘(ℝ,E)
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "Rk" => Module.finrank ℝ E


theorem second_shift (hn : IsMetricNorm (I := I₁) (M := M) g)
    (f : SF) (hi : ContMDiff I₁ I₁ ∞ i) (d : ℝ) (x : M) (v : V x) :
    second hn (fun y => f (i y) - d) x v =
      hessFun g f (i x) (mfderiv I₁ I₁ i x v) (mfderiv I₁ I₁ i x v) +
      g.inner (i x) (gradFun g f (i x)) (secondFundamentalFormAmbientAt g g i x v v) := by
  let c := intrinsicGeodesic g hn x v
  have h₀ : c 0 = x := intrinsicGeodesic_zero g hn _ _
  have hv : (mfderiv Iᵣ I₁ c 0 (1:ℝ) : E) = (v : E) := intrinsicGeodesic_mfderiv_zero g hn _ _
  have hc : ContMDiff Iᵣ I₁ ∞ c := intrinsicGeodesic_contMDiff g hn _ _
  have h := second_image g f hi hc (intrinsicGeodesic_isGeodesic g hn _ _) 0
  change deriv (deriv (fun s => f (i (c s)))) 0 =
    hessFun g f (i (c 0)) (mfderiv I₁ I₁ i (c 0) (mfderiv Iᵣ I₁ c 0 (1:ℝ) : E))
      (mfderiv I₁ I₁ i (c 0) (mfderiv Iᵣ I₁ c 0 (1:ℝ) : E)) +
    g.inner (i (c 0)) (gradFun g f (i (c 0)))
      (secondFundamentalFormAmbientAt g g i (c 0) (mfderiv Iᵣ I₁ c 0 (1:ℝ) : E)
        (mfderiv Iᵣ I₁ c 0 (1:ℝ) : E)) at h
  rw [hv,h₀] at h
  have he : deriv (fun s => f (i (c s)) - d) = deriv (fun s => f (i (c s))) := by
    funext s
    simp only [deriv_sub_const]
  change deriv (deriv (fun s => f (i (c s)) - d)) 0 = _
  rwa [he]

theorem levi_pull (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hs : HolField g J (gradG g f))
    (hi : ContMDiff I₁ I₁ ∞ i) (hh : ComplexMap J i) (d : ℝ) (x : M) (v : V x) :
    levi hn J (fun y => f (i y) - d) x v =
      2 * hessFun g f (i x) (mfderiv I₁ I₁ i x v) (mfderiv I₁ I₁ i x v) := by
  have he (y : M) (w : V y) : hessFun g f y (J y w) (J y w) = hessFun g f y w w := by
    rw [← inner_hess,← inner_hess]
    change g.inner y (leviCivitaConnection g (gradG g f) y (J y w)) _ = _
    rw [hs,hk.orthogonal]
    rfl
  rw [levi,second_shift hn f hi,second_shift hn f hi,hh,he,map_defect_pair hk hi hh,map_neg]
  ring


end AncientKRF.Soliton.Hamiltonian
end
