import KRFRank.GlobalProduct

/-! # Global isometric exchange from uniform normal charts on complete simply connected manifolds -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.TwoPlanes
open AncientKRF.Symmetry
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {hn : IsMetricNorm (I := 𝓘(ℝ,E)) g}

  {ρ : ℝ} {p q : M} {e e' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}
local notation "I₁" => 𝓘(ℝ,E)

variable (D : TangentReflection g) {c : ℝ}

local notation "I₂" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
namespace TangentReflection

open Rectangles
variable {r : ℝ} {m : M → M → M}

theorem global_of_mix [SimplyConnectedSpace M] (h : D.Parallel)
    (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) (hc : c*c = 1)
    (hmix : ∃ ρ > (0:ℝ), ∀ p, ∃ e, MixChart hn ρ p e) :
    ∃ m, D.GlobalProduct c m := by
  obtain ⟨ρ,hr,he⟩ := hmix
  choose A ha using he
  let μ := D.localMix hn A c
  have hk : D.Adapted c (ρ/100) μ := D.localMix_adapted h hr ha hc
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨F,hF,hp,hi⟩ := hk.global h.toOrthogonal hc p
  let m : M → M → M := fun x y => (F (x,y)).1
  have hef : Rectangles.exchange μ =ᶠ[𝓝 (p,p)] F := hF
  have his : Rigid (g.prod g) F := hi
  have hFm : F = Rectangles.exchange m := his.exchange_form hef
  have hem : Rectangles.exchange μ =ᶠ[𝓝 (p,p)] Rectangles.exchange m := hFm ▸ hef
  have him : Rigid (g.prod g) (Rectangles.exchange m) := hFm ▸ his
  have hpm : ∀ z, Pair (ρ/100) μ z (Rectangles.exchange m) := hFm ▸ hp
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have hall (x : M) : Rectangles.exchange μ =ᶠ[𝓝 (x,x)] Rectangles.exchange m :=
    (hk.extension h.toOrthogonal hc).along (d := fun x => (x,x)) (continuous_id.prodMk continuous_id)
      (fun y => Pair.start hk.law y) (fun y => hpm _) (t₀ := p) hem x
  refine ⟨m,him.rectangle hk.law hem,him,?_,?_,?_,?_⟩
  · exact fun z => hk.cross h.toOrthogonal hc (hpm z).1
  · exact fun z => hk.swap.cross h.toOrthogonal (by rw [neg_mul_neg,hc]) (hpm z).2
  · exact fun x => (D.projection_charts h hr ha hc (hall x)).1
  · exact fun x => (D.projection_charts h hr ha hc (hall x)).2

end TangentReflection
end AncientKRF.TwoPlanes
end
