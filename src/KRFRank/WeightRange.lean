import KRFRank.AllWeightBounds
import KRFRank.FormEigen

/-! # A compact interval of bounds for real Hessian weights -/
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
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator



theorem ricci_range_ends (hk : IsKahler g J) (hb : StrictBK g J) :
    (∃ p : M, ∃ u, g.inner p u u = 1 ∧
      ∀ y : M, ∀ v, g.inner y v v = 1 → ricciTensor g p u u ≤ ricciTensor g y v v) ∧
    (∃ q : M, ∃ w, g.inner q w w = 1 ∧
      ∀ y : M, ∀ v, g.inner y v v = 1 → ricciTensor g y v v ≤ ricciTensor g q w w) := by
  let S := ⋃ x, formValues (metricRicci g) g x
  have hc : IsCompact S := form_range _ _
  have hi : S.Nonempty := by
    let p := Classical.arbitrary M
    obtain ⟨e,_,he,_⟩ := weight_basis hk hb p
    exact ⟨_,mem_iUnion.mpr ⟨p,e 0,by simp [he],rfl⟩⟩
  have hR (x : M) (v w : TangentSpace I₁ x) :
      formAt (metricRicci g) x v w = ricciTensor g x v w := by
    rw [formAt_apply,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor]
  obtain ⟨_,hp,hp'⟩ := hc.exists_isMinOn hi continuousOn_id
  obtain ⟨_,hq,hq'⟩ := hc.exists_isMaxOn hi continuousOn_id
  obtain ⟨p,u,hu,rfl⟩ := mem_iUnion.mp hp
  obtain ⟨q,w,hw,rfl⟩ := mem_iUnion.mp hq
  refine ⟨⟨p,u,hu,fun y v hv => ?_⟩,⟨q,w,hw,fun y v hv => ?_⟩⟩
  · rw [← hR,← hR]
    exact hp' (mem_iUnion.mpr ⟨y,v,hv,rfl⟩)
  rw [← hR,← hR]
  exact hq' (mem_iUnion.mpr ⟨y,v,hv,rfl⟩)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
theorem extreme_weight {u : TangentSpace I₁ p} (hu : g.inner p u u = 1)
    (hm : (∀ v, g.inner p v v = 1 → ricciTensor g p u u ≤ ricciTensor g p v v) ∨
      (∀ v, g.inner p v v = 1 → ricciTensor g p v v ≤ ricciTensor g p u u)) :
    Weight g p u (1/2 - ricciTensor g p u u) := by
  let A := formAt (metricRicci g) p
  have hR (v w : TangentSpace I₁ p) : A v w = ricciTensor g p v w := by
    unfold A
    rw [formAt_apply,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor]
  have hs (v w) : A v w = A w v := by rw [hR,hR,ricciTensor_symm g p]
  apply inner_ext_at g p
  intro w
  rw [inner_ricciSharp,map_smul,smul_apply,smul_eq_mul,sub_sub_cancel,← hR]
  rcases hm with hl|hl
  · rw [hs]
    exact form_min_eigen hs hu (hR u u) (fun z hz => (hl z hz).trans_eq (hR z z).symm) w
  exact form_eigen hs hu (hR u u) (fun z hz => (hR z z).trans_le (hl z hz)) w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] [CompleteSpace E] in
theorem Weight.unit_ricci {u : TangentSpace I₁ p} (hu : Weight g p u a) (hn : u ≠ 0) :
    ∃ v, g.inner p v v = 1 ∧ ricciTensor g p v v = 1/2 - a := by
  obtain ⟨r,_,hr⟩ := unit_scale hn g
  have he : Weight g p (r • u) a := by rw [Weight,map_smul,hu,smul_comm]
  refine ⟨_,hr,?_⟩
  rw [← inner_ricciSharp,he,map_smul (g.inner p),smul_apply,smul_eq_mul,hr,mul_one]

end AncientKRF.Soliton
end
