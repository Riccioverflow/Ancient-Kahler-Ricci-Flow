import KRFRank.RadialInverse

/-! # Smooth charts on components fixed by a Riemannian isometry -/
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

theorem fixed_leaf_chart (hc : RiemannianMetricComplete g) (ha : Preserves g A)
    (hd : Module.finrank ℝ (fixedModel A y.val) = k) :
    Nonempty (LeafChart k E (Subtype.val : fixedComponent A p → M) y) := by
  let W := fixedModel A y.val
  let i : fixedComponent A p → M := Subtype.val
  let B : Vk ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_euclideanSpace_fin]; exact hd.symm)
  let P := W.orthogonalProjectionOnto
  have hP (v : W) : P (v:E) = v := W.orthogonalProjectionOnto_mem_subspace_eq_self v
  obtain ⟨e,he,hi⟩ := radial_injective hc y.val
  obtain ⟨L,hL,hl⟩ := he.inverse
  let c := fun x : M => B.symm (P (L x))
  let d := fun z : Vk => he.liftFixed (y := y) ha (B z)
  have h₀ : L (i y) = 0 := (congrArg L he.center.symm).trans hl.self_of_nhds
  have h₁ : c (i y) = 0 := by simp [c,h₀]
  have h₂ : Tendsto (fun v : W => (v:E)) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto
  have h₃ : Tendsto B (𝓝 0) (𝓝 0) := by simpa only [map_zero] using B.continuous.tendsto 0
  apply LeafChart.exists_of_inverse continuous_subtype_val c d
  · filter_upwards [(continuous_subtype_val.continuousAt (x := y)).tendsto.eventually hL,
      he.lift_images (y := y) ha hi _ (h₂.eventually hl)] with x hx hv
    refine ⟨(B.symm.contDiff.contDiffAt.contMDiffAt).comp (i x)
      ((P.contDiff.contDiffAt.contMDiffAt).comp (i x) hx),?_⟩
    obtain ⟨v,hv,rfl⟩ := hv
    change L (e (v:E)) = (v:E) at hv
    change he.liftFixed (y := y) ha (B (B.symm (P (L (e (v:E)))))) = _
    rw [B.apply_symm_apply,hv,hP]
  rw [h₁]
  filter_upwards [h₃.eventually (h₂.eventually he.smooth),
    h₃.eventually (h₂.eventually hl)] with z hz hz'
  have hs : ContMDiffAt Ik I₁ ∞ (i ∘ d) z := by
    change ContMDiffAt Ik I₁ ∞ (e ∘ (W.subtypeL ∘ B)) z
    exact hz.comp z ((W.subtypeL.contDiff.contDiffAt.contMDiffAt).comp z
      B.contDiff.contDiffAt.contMDiffAt)
  refine ⟨hs.continuousAt.codRestrict (fun w => (d w).property),hs,?_⟩
  change B.symm (P (L (e (B z : E)))) = z
  change L (e (B z : E)) = (B z : E) at hz'
  rw [hz',hP,B.symm_apply_apply]

end AncientKRF.Soliton
end
