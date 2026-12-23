import KRFRank.FlowCost
import KRFRank.MapLevi
import KRFRank.LeviLinear
import KRFRank.IntegralSecond
import KRFRank.UniformFrankel

/-! # Exact Levi form of the accumulated height -/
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

variable [CompleteSpace E] [CompactSpace M]


theorem cost_second (hn : IsMetricNorm (I := I₁) (M := M) g) (f : SF)
    (d a b : ℝ) (x : M) (v : V x) :
    TwoDerivs (cost g f d a b ∘ intrinsicGeodesic g hn x v) ∧
    Continuous (fun t => second hn (fun y => f (rise g f t y) - d) x v) ∧
    second hn (cost g f d a b) x v =
      ∫ t in a..b, second hn (fun y => f (rise g f t y) - d) x v := by
  let c := intrinsicGeodesic g hn x v
  have hc : ContMDiff Iᵣ I₁ ∞ c := intrinsicGeodesic_contMDiff g hn _ _
  have hg : ContMDiff 𝓘(ℝ,ℝ × ℝ) I₁ ∞
      (fun z : ℝ × ℝ => rise g f z.2 (c z.1)) :=
    (rise_regular g f).comp (contDiff_snd.contMDiff.prodMk (hc.comp contDiff_fst.contMDiff))
  have ht : ContDiff ℝ ∞ (fun z : ℝ × ℝ => f (rise g f z.2 (c z.1)) - d) :=
    (f.contMDiff.comp hg).contDiff.sub contDiff_const
  exact integral_second ht a b

theorem cost_regular (hn : IsMetricNorm (I := I₁) (M := M) g)
    (f : SF) (d a b : ℝ) : Regular hn (cost g f d a b) :=
  fun x v => (cost_second hn f d a b x v).1

theorem cost_levi (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hs : HolField g J (gradG g f))
    (d a b : ℝ) (x : M) (v : V x) :
    levi hn J (cost g f d a b) x v = expansion g f x v b - expansion g f x v a := by
  obtain ⟨_,hv,hv'⟩ := cost_second hn f d a b x v
  obtain ⟨_,hw,hw'⟩ := cost_second hn f d a b x (J x v)
  rw [levi,hv',hw',← intervalIntegral.integral_add (hv.intervalIntegrable _ _)
    (hw.intervalIntegrable _ _)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_)
    ((hv.intervalIntegrable _ _).add (hw.intervalIntegrable _ _))
  change HasDerivAt _ (levi hn J (fun y => f (rise g f t y) - d) x v) t
  have hh : ComplexMap J (rise g f t) := hs.preserves hk t
  rw [levi_pull hn hk hs (rise_smooth g f t) hh]
  exact expansion_deriv g f x v t


end AncientKRF.Soliton.Hamiltonian
end
