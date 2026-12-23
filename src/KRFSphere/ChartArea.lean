import KRFSphere.ExactArea
import KRFSurface.Extension
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Injective
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates

/-! # A chartwise positive area test on a compact source -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative)

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {q : SmoothRiemannianMetric 𝓘(ℝ,E) M} {B : TangentJ 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₁" => 𝓘(ℝ,E)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]
  [T2Space Y] [SigmaCompactSpace Y] {g : SmoothRiemannianMetric 𝓘(ℝ,D) Y}
  {U : TangentJ 𝓘(ℝ,D) Y}
local notation "I₂" => 𝓘(ℝ,D)

def PositiveAt (q : SmoothRiemannianMetric I₁ M) (B : TangentJ I₁ M)
    (u : ℂ → M) (z : ℂ) : Prop :=
  0 < q.inner (u z) (B (u z) (mfderiv I₀ I₁ u z (1:ℂ))) (mfderiv I₀ I₁ u z Complex.I)

theorem Exact.no_charts [CompactSpace Y] [Nonempty Y] [NeZero (Module.finrank ℝ D)]
    (h : Exact q B) (hk : IsKahler g U) (f : Y → M)
    (ht : ∀ x : Y, ∃ (u : ℂ → Y) (z : ℂ), u z = x ∧ Holomorphic U u ∧
      IsLocalDiffeomorphAt I₀ I₂ ∞ u z ∧ ContMDiffAt I₀ I₁ ∞ (f ∘ u) z ∧
      PositiveAt q B (f ∘ u) z) : False := by
  have hf : ContMDiff I₂ I₁ ∞ f := by
    intro x
    obtain ⟨u,z,rfl,_,hu,hf',_⟩ := ht x
    exact hu.contMDiffAt_of_comp hf'
  obtain ⟨α,hα⟩ := h
  apply no_exact_pullback hk hf α
  intro x v hv
  obtain ⟨u,z,rfl,hj,hu,_,hp⟩ := ht x
  obtain ⟨a,ha⟩ := (hu.mfderivToContinuousLinearEquiv (by decide)).surjective v
  let b : ℂ := a
  change mfderiv I₀ I₂ u z b = v at ha
  have hann : b ≠ 0 := by
    intro hz
    have hh : (b : TangentSpace I₀ z) = 0 := hz
    rw [hh,map_zero] at ha
    exact hv ha.symm
  have hc (w : ℂ) := mfderiv_comp_apply z
    (hf.mdifferentiableAt (x := u z) (by decide)) (hj.smooth.mdifferentiableAt (by decide)) w
  have h' : Exact q B := ⟨α,hα⟩
  have hl := h'.rotate (x := f (u z)) (mfderiv I₀ I₁ (f ∘ u) z) hp hann
  change 0 < q.inner (f (u z)) (B (f (u z)) (mfderiv I₀ I₁ (f ∘ u) z b))
    (mfderiv I₀ I₁ (f ∘ u) z (b * Complex.I)) at hl
  rw [hc,hc,Surface.complex_linear hk hj,ha] at hl
  rw [hα]
  exact hl

end AncientKRF.Sphere.Dolbeault
end
