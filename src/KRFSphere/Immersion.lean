import KRFDescent.Complement
import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Basic

/-! # Composition of holomorphic isometric immersions -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Morse

namespace AncientKRF.Sphere
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] 
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type v} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ,F) N} {K : TangentJ 𝓘(ℝ,F) N}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {P : Type w} [TopologicalSpace P] [ChartedSpace D P] [IsManifold 𝓘(ℝ,D) ∞ P]
  {k : SmoothRiemannianMetric 𝓘(ℝ,D) P} {L : TangentJ 𝓘(ℝ,D) P}

structure HolomorphicImmersion
    (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (J : TangentJ 𝓘(ℝ,E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ,F) N) (K : TangentJ 𝓘(ℝ,F) N)
    (e : M → N) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ e
  isometry : ∀ x v w, h.inner (e x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) e x v)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) e x w) = g.inner x v w
  complex : ∀ x v, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) e x (J x v) =
    K (e x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) e x v)

theorem HolomorphicImmersion.refl : HolomorphicImmersion g J g J id := by
  refine ⟨contMDiff_id,?_,?_⟩
  · intro x v w
    rw [mfderiv_id]
    rfl
  · intro x v
    rw [mfderiv_id]
    rfl

theorem HolomorphicImmersion.comp {e : M → N} {f : N → P}
    (hf : HolomorphicImmersion h K k L f) (he : HolomorphicImmersion g J h K e) :
    HolomorphicImmersion g J k L (f ∘ e) := by
  have hd x := mfderiv_comp_apply x (hf.smooth.mdifferentiableAt (by decide) (x := e x))
    (he.smooth.mdifferentiableAt (by decide) (x := x))
  refine ⟨hf.smooth.comp he.smooth,?_,?_⟩
  · intro x v w
    rw [hd,hd]
    exact (hf.isometry (e x) _ _).trans (he.isometry x v w)
  · intro x v
    rw [hd,hd,he.complex]
    exact hf.complex (e x) _

theorem HolomorphicImmersion.injective_derivative {e : M → N}
    (he : HolomorphicImmersion g J h K e) (x : M) :
    Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) e x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have hi := he.isometry x v v
  rw [hv,map_zero] at hi
  exact (g.pos x v hn).ne hi

end AncientKRF.Sphere
end
