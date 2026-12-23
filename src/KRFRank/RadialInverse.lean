import KRFRank.FixedImages
import KRFRank.SurfaceInverse
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Injective

/-! # The local logarithm in a radial chart -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E




open Rectangles
variable {y : fixedComponent A p} {k : ℕ}
local notation "Vk" => EuclideanSpace ℝ (Fin k)
local notation "Ik" => 𝓘(ℝ,Vk)

omit [ConnectedSpace M] [CompactSpace M] [CompleteSpace E] [NeZero Rk] [T2Space M] in
theorem RadialChart.mfderiv_zero (he : RadialChart g p e) (v : E) :
    (mfderiv I₁ I₁ e 0 v : E) = v := by
  let d := fun s : ℝ => s • v
  have hd : HasDerivAt d v 0 := ((hasDerivAt_id' (0:ℝ)).smul_const v).congr_deriv (one_smul ℝ _)
  have hh : mfderiv Iᵣ I₁ d 0 (1:ℝ) = v := by
    rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
    exact one_smul ℝ v
  have hz : d 0 = 0 := zero_smul _ _
  have hu := mfderiv_comp_apply 0
    ((show ContMDiffAt I₁ I₁ ∞ e (d 0) by rw [hz]; exact he.smooth.self_of_nhds).mdifferentiableAt
      (by decide)) hd.differentiableAt.mdifferentiableAt (1:ℝ)
  rw [hh,hz] at hu
  exact hu.symm.trans (he.geodesic v).2.2

omit [ConnectedSpace M] [CompactSpace M] [CompleteSpace E] [NeZero Rk] [T2Space M] in
theorem RadialChart.inverse (he : RadialChart g p e) :
    ∃ L : M → E, (∀ᶠ y in 𝓝 p, ContMDiffAt I₁ I₁ ∞ L y) ∧
      ∀ᶠ v in 𝓝 (0:E), L (e v) = v := by
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp he.smooth
  have hd : IsLocalDiffeomorphAt I₁ I₁ ∞ e 0 :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_injective_mfderiv
      (fun z hz => (hU hz).contMDiffWithinAt) ho hp rfl
      (fun v w h => (he.mfderiv_zero v).symm.trans (h.trans (he.mfderiv_zero w)))
  obtain ⟨φ,hφ,heq⟩ := hd
  have h₀ : φ 0 = p := (heq hφ).symm.trans he.center
  refine ⟨φ.symm,?_,?_⟩
  · have ht : p ∈ φ.target := h₀ ▸ φ.map_source hφ
    filter_upwards [φ.open_target.mem_nhds ht] with y hy
    exact φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds hy)
  filter_upwards [φ.open_source.mem_nhds hφ] with v hv
  exact (congrArg φ.symm (heq hv)).trans (φ.left_inv hv)

end AncientKRF.Soliton
end
