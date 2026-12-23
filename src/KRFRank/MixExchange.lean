import KRFRank.RectangleRigid
import KRFRank.MixDistance
import DifferentialGeometry.Geometry.Metric.Product

/-! # The local exchange on two copies of the manifold is an isometry -/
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
  [NeZero (Module.finrank ℝ E)] {M : Type*} [MetricSpace M] [ChartedSpace E M]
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

structure Cross (D : TangentReflection g) (c : ℝ) (z : M × M) (a : M × M → M) : Prop where
  smooth : ContMDiffAt I₂ I₁ ∞ a z
  norm : ∀ v : TangentSpace I₂ z,
    g.inner (a z) (mfderiv I₂ I₁ a z v) (mfderiv I₂ I₁ a z v) =
      D.energy c z.1 v.1 + D.energy (-c) z.2 v.2

theorem mix_cross (h : D.Parallel) (he : Normal hn ρ p e) (hc : c*c = 1)
    {z : M × M} (hx : z.1 ∈ e.target) (hy : z.2 ∈ e.target) :
    D.Cross c z (fun x => D.mix hn p e c x.1 x.2) := by
  refine ⟨D.mix_smooth hn c p contMDiffAt_fst contMDiffAt_snd hx hy,fun v => ?_⟩
  have hh := D.mix_norm h he hc (I := I₂) (z := z) (f := Prod.fst) (k := Prod.snd)
    contMDiffAt_fst contMDiffAt_snd hx hy v
  rw [mfderiv_fst,mfderiv_snd] at hh
  exact hh

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)] in
theorem cross_iso (hd : D.Orthogonal) (hc : c*c = 1)
    {U : Set (M × M)} (ho : IsOpen U)
    {a b : M × M → M}
    (ha : ∀ z ∈ U, D.Cross c z a) (hb : ∀ z ∈ U, D.Cross (-c) z b) :
    ∀ z ∈ U, Rectangles.IsoAt (g.prod g) z (fun y => (a y,b y)) := by
  intro z hz
  refine Rectangles.iso_of_norm ho
    (fun y hy => (ha _ hy).smooth.prodMk (hb _ hy).smooth) (fun y hy v => ?_) hz
  rw [SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner,
    mfderiv_prodMk ((ha y hy).smooth.mdifferentiableAt (by simp)) ((hb y hy).smooth.mdifferentiableAt (by simp))]
  have h₁ := (ha y hy).norm v
  have h₂ := (hb y hy).norm v
  rw [neg_neg] at h₂
  have hp (x : M) (w : E) : D.energy c x w + D.energy (-c) x w = g.inner x w w :=
    D.project_norm hd hc x w
  refine (congrArg₂ (· + ·) h₁ h₂).trans ?_
  rw [← hp,← hp]
  ring

def exchange (hn : IsMetricNorm (I := 𝓘(ℝ,E)) g) (p : M)
    (e : PartialDiffeomorph I₁ I₁ E M ∞) (c : ℝ) (x : M × M) : M × M :=
  (D.mix hn p e c x.1 x.2,D.mix hn p e (-c) x.1 x.2)

theorem exchange_iso (h : D.Parallel) (he : Normal hn ρ p e) (hc : c*c = 1) :
    ∀ z ∈ e.target ×ˢ e.target, Rectangles.IsoAt (g.prod g) z (D.exchange hn p e c) :=
  D.cross_iso h.toOrthogonal hc (e.open_target.prod e.open_target)
    (a := fun x => D.mix hn p e c x.1 x.2) (b := fun x => D.mix hn p e (-c) x.1 x.2)
    (fun _ hz => D.mix_cross h he hc hz.1 hz.2)
    (fun _ hz => D.mix_cross h he (by rw [neg_mul_neg,hc]) hz.1 hz.2)

end TangentReflection
end AncientKRF.TwoPlanes
end
