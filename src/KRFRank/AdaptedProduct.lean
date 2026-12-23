import KRFRank.MixAtlas
import KRFRank.PairContinuation

/-! # Block energies for the local product in varying charts -/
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

open Rectangles
variable {r : ℝ} {m : M → M → M}

def block (c : ℝ) (f : M × M → M) (z : M × M) (v : TangentSpace I₂ z) :=
  D.energy c (f z) (mfderiv I₂ I₁ f z v)

structure Adapted (D : TangentReflection g) (c r : ℝ) (m : M → M → M) : Prop where
  law : LocalProduct r m
  jets : ∀ {z : M × M} {f k : M × M → M},
    ContMDiffAt I₂ I₁ ∞ f z → ContMDiffAt I₂ I₁ ∞ k z → dist (f z) (k z) < r →
    let a := fun x => m (f x) (k x)
    ContMDiffAt I₂ I₁ ∞ a z ∧ ∀ v : TangentSpace I₂ z,
      D.block c a z v = D.block c f z v ∧ D.block (-c) a z v = D.block (-c) k z v

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)] in 
omit [FiniteDimensional ℝ E] in
theorem block_congr {a b : M × M → M} {z : M × M} (he : a =ᶠ[𝓝 z] b)
    (c : ℝ) (v : TangentSpace I₂ z) : D.block c a z v = D.block c b z v := by
  have hd : (mfderiv I₂ I₁ a z : E × E →L[ℝ] E) = mfderiv I₂ I₁ b z := he.mfderiv_eq
  exact congrArg₂ (D.energy c) he.eq_of_nhds (DFunLike.congr_fun hd v)

variable {D}

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)] in
omit [FiniteDimensional ℝ E] in
theorem Adapted.swap (ha : D.Adapted c r m) : D.Adapted (-c) r (Function.swap m) := by
  refine ⟨ha.law.swap,?_⟩
  intro z f k hf hk hh
  obtain ⟨hs,hv⟩ := ha.jets hk hf (by rw [dist_comm]; exact hh)
  refine ⟨hs,fun v => ?_⟩
  rw [neg_neg]
  exact ⟨(hv v).2,(hv v).1⟩

variable (D)

theorem localMix_adapted {A : M → PartialDiffeomorph I₁ I₁ E M ∞}
    (h : D.Parallel) (hr : 0 < ρ) (ha : ∀ p, MixChart hn ρ p (A p))
    (hc : c*c = 1) : D.Adapted c (ρ/100) (D.localMix hn A c) := by
  refine ⟨D.localMix_law h hr ha hc,?_⟩
  intro z f k hf hk hh
  let p := f z
  have hx : f z ∈ Metric.ball p (ρ/4) := Metric.mem_ball_self (by positivity)
  have hy : k z ∈ Metric.ball p (ρ/4) := by
    rw [Metric.mem_ball,dist_comm]
    exact hh.trans (by linarith only [hr])
  have ht {x} (hu : x ∈ Metric.ball p (ρ/4)) : x ∈ (A p).target := by
    rw [(ha p).target,Metric.mem_ball]
    rw [Metric.mem_ball] at hu
    linarith only [hr,hu]
  let a := fun x => D.mix hn p (A p) c (f x) (k x)
  have he : (fun x => D.localMix hn A c (f x) (k x)) =ᶠ[𝓝 z] a := by
    filter_upwards [hf.continuousAt (Metric.isOpen_ball.mem_nhds hx),
      hk.continuousAt (Metric.isOpen_ball.mem_nhds hy)] with y hy₁ hy₂
    exact D.localMix_eq h ha hc (p := p) hy₁ hy₂
  have hs : ContMDiffAt I₂ I₁ ∞ a z := D.mix_smooth hn c p hf hk (ht hx) (ht hy)
  exact ⟨hs.congr_of_eventuallyEq he,fun v =>
    ⟨(D.block_congr he c v).trans (D.mix_energy h (ha p).toNormal hc hf hk (ht hx) (ht hy) v),
    (D.block_congr he (-c) v).trans (D.mix_other_energy h (ha p).toNormal hc hf hk (ht hx) (ht hy) v)⟩⟩

end TangentReflection
end AncientKRF.TwoPlanes
end
