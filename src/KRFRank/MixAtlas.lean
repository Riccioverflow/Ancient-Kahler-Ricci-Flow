import KRFRank.MixAgree
import KRFRank.MixLaw
import KRFRank.LocalProduct

/-! # A single local product on a uniform neighbourhood of the diagonal -/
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
  [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {hn : IsMetricNorm (I := 𝓘(ℝ,E)) g}

  {ρ : ℝ} {p q : M} {e e' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}
local notation "I₁" => 𝓘(ℝ,E)

variable (D : TangentReflection g) {c : ℝ}

local notation "I₂" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
namespace TangentReflection
omit [T2Space (TangentBundle 𝓘(ℝ,E) M)]

def localMix (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g)
    (A : M → PartialDiffeomorph I₁ I₁ E M ∞) (c : ℝ) (x y : M) :=
  D.mix hn x (A x) c x y

theorem localMix_eq {A : M → PartialDiffeomorph I₁ I₁ E M ∞}
    (h : D.Parallel) (ha : ∀ p, MixChart hn ρ p (A p))
    (hc : c*c = 1) {x y : M} (hx : dist x p < ρ/4) (hy : dist y p < ρ/4) :
    D.localMix hn A c x y = D.mix hn p (A p) c x y :=
  (D.mix_center (y := y) h (ha p).toNormal (ha x).toNormal hc
    (by linarith only [hx,dist_nonneg (x := x) (y := p)])
    (by linarith only [hx,hy,dist_triangle_right y x p])).symm

theorem localMix_law {A : M → PartialDiffeomorph I₁ I₁ E M ∞}
    (h : D.Parallel) (hr : 0 < ρ) (ha : ∀ p, MixChart hn ρ p (A p))
    (hc : c*c = 1) : Rectangles.LocalProduct (ρ/100) (D.localMix hn A c) := by
  let m := D.localMix hn A c
  have ht {x p : M} (hx : dist x p < ρ/4) : x ∈ (A p).target := by
    rw [(ha p).target,Metric.mem_ball]
    linarith only [hx,hr]
  have hd (p : M) : m p p = p := D.mix_self (ha p).toNormal c (ht (by rw [dist_self]; positivity))
  have hl {p x y z : M} (hx : dist x p < ρ/4) (hy : dist y p < ρ/4) (hz : dist z p < ρ/4) :
      dist (m x z) (m y z) ≤ dist x y := by
    dsimp only [m]
    rw [D.localMix_eq h ha hc hx hz,D.localMix_eq h ha hc hy hz]
    exact D.mix_dist h (ha p).toNormal hc hx hy (ht hz)
  have hk {p x y z : M} (hx : dist x p < ρ/4) (hy : dist y p < ρ/4) (hz : dist z p < ρ/4) :
      dist (m z x) (m z y) ≤ dist x y := by
    dsimp only [m]
    rw [D.localMix_eq h ha hc hz hx,D.localMix_eq h ha hc hz hy,
      D.mix_swap c z x,D.mix_swap c z y]
    exact D.mix_dist h (ha p).toNormal (by rw [neg_mul_neg,hc]) hx hy (ht hz)
  have hs {x p : M} (hx : dist x p < 4*(ρ/100)) : dist x p < ρ/4 := by linarith only [hx,hr]
  have hb {p x y : M} (hx : dist x p < 4*(ρ/100)) (hy : dist y p < 4*(ρ/100)) :
      dist (m x y) p < ρ/4 := by
    have hp : dist p p < ρ/4 := by rw [dist_self]; positivity
    have hh := hk (hs hy) hp hp
    rw [hd] at hh
    exact ((dist_triangle _ (m p y) _).trans (add_le_add (hl (hs hx) hp (hs hy)) hh)).trans_lt
      (by linarith only [hx,hy,hr])
  refine ⟨by positivity,hd,fun a b d => hl (hs a) (hs b) (hs d),
    fun a b d => hk (hs a) (hs b) (hs d),?_⟩
  intro p x y z w hx hy hz hw
  rw [D.localMix_eq h ha hc (hb hx hy) (hb hz hw)]
  dsimp only [m]
  rw [D.localMix_eq h ha hc (hs hx) (hs hy),
    D.localMix_eq h ha hc (hs hz) (hs hw),D.localMix_eq h ha hc (hs hx) (hs hw)]
  exact D.rectangle h.toOrthogonal (ha p) hc (by linarith) (by linarith) (by linarith) (by linarith)

end TangentReflection
end AncientKRF.TwoPlanes
end
