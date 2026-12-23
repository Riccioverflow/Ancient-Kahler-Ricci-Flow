import FullKRF.DistanceProbe
import FullKRF.DistanceBasis
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Injective

/-! # Local coordinates given by squared distances to arbitrarily close points -/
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
namespace DistanceCharts
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "Iₙ" => (𝓡 n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Topology.Manifold

local notation "Iₚ" => 𝓘(ℝ, Fin n → ℝ)
variable [ConnectedSpace M] [NeZero n]

theorem coordinates (G : SmoothRiemannianMetric Iₙ M) (hG : RiemannianMetricComplete G)
    (x : M) {U : Set M} (hu : U ∈ 𝓝 x) :
    ∃ z : Fin n → M, (∀ i, z i ∈ U) ∧
      IsLocalDiffeomorphAt Iₙ Iₚ ∞ (fun y i => sqDist G (z i) y) x := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace Iₙ M
  obtain ⟨V,hV,hx,hs⟩ := Comparison.Distance.exists_open_contMDiff_riemannianEDistOf_sq G x
  let W := U ∩ V
  let D : W → Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun z => (mfderiv Iₙ Iᵣ (sqDist G z.val) x).toLinearMap
  have hd := select D (by
    intro v hv
    by_contra hn
    obtain ⟨z,hz,_,hz'⟩ := separates G hG x (inter_mem hu (hV.mem_nhds hx)) v hn
    exact hz' (hv ⟨z,hz⟩))
  rw [finrank_euclideanSpace_fin] at hd
  obtain ⟨a,ha⟩ := hd
  let f (y : M) := fun i => sqDist G (a i).val y
  have hf : ContMDiffOn Iₙ Iₚ ∞ f V := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    exact (hs.contMDiffAt ((hV.prod hV).mem_nhds ⟨hy,(a i).property.2⟩)).comp y
      (contMDiffAt_id.prodMk contMDiffAt_const)
  refine ⟨fun i => (a i).val,fun i => (a i).property.1,?_⟩
  apply isLocalDiffeomorphAt_of_injective_mfderiv hf hV hx (by simp)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply ha
  intro i
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have h₁ : MDifferentiableAt Iₚ Iᵣ p (f x) :=
    (hasMFDerivAt_iff_hasFDerivAt.mpr p.hasFDerivAt).mdifferentiableAt
  have h₂ := (hf.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
  change mfderiv Iₙ Iᵣ (p ∘ f) x v = 0
  rw [mfderiv_comp_apply x h₁ h₂,hv,map_zero]

end DistanceCharts

end Paper
end AncientKRF
end
