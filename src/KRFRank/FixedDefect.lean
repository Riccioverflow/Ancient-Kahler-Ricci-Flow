import KRFRank.FixedGeodesy

/-! # Vanishing of the full bilinear second fundamental form -/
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


theorem FixedInclusion.zero_defect (h : FixedInclusion g A b i) (z : N)
    (u v : TangentSpace Ik z) : secondFundamentalFormAmbientAt b g i z u v = 0 := by
  have hd (w : TangentSpace Ik z) : secondFundamentalFormAmbientAt b g i z w w = 0 := by
    obtain ⟨c,hc,_,hw⟩ := exists_contMDiff_curve_with_velocity_range_subset
      (I := Ik) BoundarylessManifold.isInteriorPoint w (univ_mem : univ ∈ 𝓝 z)
    have hz := secondFundamentalFormAmbientAt_diagonal_along_curve b g h.regular c hc 0
    rw [h.totally_geodesic c 0 hc] at hz
    have he := congrArg (fun q : TangentBundle Ik N =>
      secondFundamentalFormAmbientAt b g i q.1 q.2 q.2) hw
    exact he.symm.trans hz
  have ha := hd (u+v)
  rw [map_add,map_add,add_apply,add_apply,hd u,hd v,zero_add,add_zero,
    secondFundamentalFormAmbientAt_symmetric b g ((h.regular z).of_le (by decide)) v u] at ha
  have ht : (2:ℝ) • secondFundamentalFormAmbientAt b g i z u v = 0 := by
    rw [two_smul]
    exact ha
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

end AncientKRF.Soliton
end
