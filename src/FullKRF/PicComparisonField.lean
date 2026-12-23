import FullKRF.PicComparisonOrbit

/-! # Extending the invariant affine representative by parallel transport -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}
variable [NeZero n] [ConnectedSpace M]

theorem exists_coherent (hp : ParallelNull G) (hc : RiemannianMetricComplete G) :
    ∃ D : ∀ x : M, Operator (TangentSpace Iₙ x), Coherent G D ∧
      ∀ y : M, operator G y - D y ∈ directions (orbitAt G y) := by
  let x := Classical.arbitrary M
  have hb (y : M) : ∃ A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y,
      Transport G (p := x) (q := y) A := by
    obtain ⟨γ,hγ,h₀,h₁⟩ := join_points hc x y
    rw [← h₀,← h₁]
    exact ⟨_,Transport.step hγ zero_lt_one⟩
  choose A hA using hb
  obtain ⟨T,hT,hi⟩ := invariant_point hp x
  let D (y : M) := back (A y).symm T
  refine ⟨D,?_,?_⟩
  · intro y z B hB
    have hh := hi _ (((hA y).trans hB).trans (hA z).symm)
    apply (back (A y)).injective
    change back (((A y).trans B).trans (A z).symm) T = back (A y) (back (A y).symm T)
    exact hh.trans (back_inv (A y).symm T).symm
  intro y
  have hh := move_direction (hA y).symm hT
  rw [map_sub] at hh
  have hf := in_directions (mem_orbit G y) (move_orbit (hA y).symm _ (mem_orbit G x))
  have hh' := (directions (orbitAt G y)).add_mem hf hh
  rwa [sub_add_sub_cancel] at hh'

omit [SigmaCompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem mem_span {T : Operator (TangentSpace Iₙ x)}
    (ht : operator G x - T ∈ directions (orbitAt G x)) :
    T ∈ Submodule.span ℝ (orbitAt G x) := by
  have hh := (Submodule.span ℝ (orbitAt G x)).sub_mem (Submodule.subset_span (mem_orbit G x))
    (directions_le _ ht)
  rwa [sub_sub_cancel] at hh

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
