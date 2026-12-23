import KRFFactor.CompactNormal
import KRFFactor.NormalGradient
import KRFFactor.ReflectedTrace

/-! # The Ricci tensor respects the compact fibers of a holomorphic submersion -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

open Sphere
variable [I.Boundaryless] {f : M → ℝ}
open DifferentialGeometry.DifferentialForm (pullback exteriorDerivative_pullback pullback_apply)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {N : Type*} [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [CompactSpace N]
  {a : SmoothRiemannianMetric 𝓘(ℝ,D) N} {A : TangentJ 𝓘(ℝ,D) N}
  {ι : N → M}
local notation "I₂" => 𝓘(ℝ,D)

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {X : Type*} [TopologicalSpace X] [ChartedSpace L X] [IsManifold 𝓘(ℝ,L) ∞ X] [T2Space X]
  {b : SmoothRiemannianMetric 𝓘(ℝ,L) X} {B : TangentJ 𝓘(ℝ,L) X}
  {pr : M → X}

local notation "I₃" => 𝓘(ℝ,L)

structure FiberData (J : TangentJ I M) (A : TangentJ I₂ N) (B : TangentJ I₃ X)
    (ι : N → M) (pr : M → X) : Prop where
  slice : ContMDiff I₂ I ∞ ι
  proj : ContMDiff I I₃ ∞ pr
  hc : ∀ y v, mfderiv I₂ I ι y (A y v) = J (ι y) (mfderiv I₂ I ι y v)
  hJ : ∀ x v, mfderiv I I₃ pr x (J x v) = B (pr x) (mfderiv I I₃ pr x v)
  submersion : ∀ y, Function.Surjective (mfderiv I I₃ pr (ι y))
  exactness : ∀ y v, mfderiv I I₃ pr (ι y) v = 0 ↔ ∃ t, mfderiv I₂ I ι y t = v

theorem FiberData.mixed (h : FiberData J A B ι pr)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (ha : IsKahler a A) (hx : IsKahler b B)
    (y : N) (v : TangentSpace I (ι y)) (hv : mfderiv I I₃ pr (ι y) v = 0)
    (w : TangentSpace I (ι y))
    (hw : ∀ u, mfderiv I I₃ pr (ι y) u = 0 → g.inner (ι y) u w = 0) :
    ricciTensor g (ι y) v w = 0 := by
  refine mixed_ricci hk (hb _) (mfderiv I I₃ pr (ι y)).ker ?_ v hv w hw
  intro u hu z hz
  obtain ⟨φ,hφ,rfl⟩ := normal_gradient g h.proj (ι y) (h.submersion y) z hz
  obtain ⟨t,rfl⟩ := (h.exactness y u).mp hu
  refine (compact_normal hk hb ha h.slice h.hc (hφ.comp h.proj) ?_ y t).1
  intro q r s
  rw [levi_natural hk hx h.proj h.hJ hφ, (h.exactness q _).mpr ⟨r,rfl⟩,
    LinearMap.map_zero, LinearMap.zero_apply]

end AncientKRF.Factor
end
