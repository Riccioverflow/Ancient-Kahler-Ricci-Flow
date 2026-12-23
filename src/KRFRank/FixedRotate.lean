import KRFRank.FixedAxis
import KRFCover.Rotate

/-! # Smoothness of the ambient complex structure along the fixed immersion -/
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
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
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

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] {b : SmoothRiemannianMetric (𝓡 k) N} {i : N → M}


open Parallel
variable [T2Space M]

theorem FixedInclusion.rotate (h : FixedInclusion g A b i) (hk : IsKahler g J)
    (V : ∀ z : N, TangentSpace I₁ (i z))
    (hv : ContMDiff Ik (I₁).tangent ∞ (fun z => (⟨i z,V z⟩ : TangentBundle I₁ M))) :
    ContMDiff Ik (I₁).tangent ∞ (fun z => (⟨i z,J (i z) (V z)⟩ : TangentBundle I₁ M)) := by
  intro z
  let a := i z
  let e := trivializationAt E (TangentSpace I₁) a
  have ha : a ∈ chartLeviCivitaGoodSet (I := I₁) a := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact mem_extChartAt_source _
  have ho : IsOpen (chartLeviCivitaGoodSet (I := I₁) a) := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact isOpen_extChartAt_source _
  have ht := (contMDiffAt_totalSpace_iff.mp (hv z)).2
  have hm := (Cover.parallel_at hk a).matrix_smooth ha
  have hc := (contMDiffAt_extChartAt' (chartLeviCivitaGoodSet_mem_chartAt_source ha)).comp z
    (h.regular z)
  refine contMDiffAt_totalSpace_iff.mpr ⟨h.regular z,?_⟩
  apply (((hm.contMDiffAt).comp z hc).clm_apply ht).congr_of_eventuallyEq
  filter_upwards [(h.regular z).continuousAt.preimage_mem_nhds (ho.mem_nhds ha)] with w hw
  have hb : i w ∈ e.baseSet := chartLeviCivitaGoodSet_mem_baseSet hw
  have he := matrix_vector J (show i w ∈ chartLeviCivitaGoodSet (I := I₁) a from hw) (V w)
  unfold trivToE at he
  rw [e.continuousLinearMapAt_apply_of_mem ℝ hb,e.continuousLinearMapAt_apply_of_mem ℝ hb] at he
  exact he.symm

end AncientKRF.Soliton
end
