import KRFRank.TestKernel

/-! # Global ordering of the two planes on a simply connected slice -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I


open TensorNabla.Regularity Continuation
open Filter Set
open scoped Topology
local notation "VF" => ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)
local notation "ℝ₁" => 𝓘(ℝ,ℝ)
variable {e : Fin 4 → TangentSpace I x}


structure PlaneOrder (g : SmoothRiemannianMetric I M) (J : TangentJ I M) where
  form : ∀ x : M, TangentSpace I x → TangentSpace I x → ℝ
  frame : ∀ x, ∃ e, ProductAt g J x e ∧ form x = contrast g x e
  smooth : ∀ U V : VF, ContMDiff I ℝ₁ ∞ (fun y => form y (U y) (V y))

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem ProductAt.flip (he : ProductAt g J x e) :
    ProductAt g J x ![e 2,e 3,e 0,e 1] := by
  refine ⟨⟨?_,he.second,he.first⟩,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [he.orth]
  intro a b c d
  rw [he.formula]
  exact add_comm _ _

theorem ProductSlice.choose_frame (h : ProductSlice g J) {f : VF × VF → ℝ}
    (hf : Root (testKernel g J) x f) :
    ∃ e, ProductAt g J x e ∧ ∀ U V : VF, f (U,V) = contrast g x e (U x) (V x) := by
  obtain ⟨e,he,_⟩ := h.split x
  let q := fun A : VF × VF => contrast g x e (A.1 x) (A.2 x)
  have hq : Root (testKernel g J) x q := fun _ _ => h.split_kernel he _ _ _ _
  obtain ⟨A,hA⟩ := h.test_rank.pos x
  rcases hf.sign hq hA with h'|h'
  · exact ⟨e,he,fun U V => congrFun h' (U,V)⟩
  refine ⟨_,he.flip,fun U V => ?_⟩
  rw [h']
  exact neg_sub _ _

theorem ProductSlice.ordering [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (h : ProductSlice g J) :
    Nonempty (PlaneOrder g J) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨f,hc,hf⟩ := h.test_rank.global_root x
  choose e he hfe using fun y => h.choose_frame (hf y)
  refine ⟨⟨fun y => contrast g y (e y),fun y => ⟨e y,he y,rfl⟩,?_⟩⟩
  intro U V z
  obtain ⟨W,hw⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) z (e z 0)
  let A := (W,W)
  have ha : 0 < f z A := by
    unfold A
    rw [hfe,hw,(he z).toAdapted.contrast_first]
    exact zero_lt_one
  have hk : 0 < testKernel g J z A A := by rw [hf z A A]; exact mul_pos ha ha
  have hd : ContMDiffAt I ℝ₁ ∞ (fun y => Real.sqrt (testKernel g J y A A)) z :=
    ((contDiffAt_id.sqrt hk.ne').contMDiffAt).comp z (h.smooth_testKernel A A z)
  apply ((h.smooth_testKernel A (U,V) z).div₀ hd (Real.sqrt_pos.mpr hk).ne').congr_of_eventuallyEq
  filter_upwards [(hc A).continuousAt.eventually (lt_mem_nhds ha)] with y hy
  change contrast g y (e y) (U y) (V y) = testKernel g J y A (U,V) / Real.sqrt (testKernel g J y A A)
  change 0 < f y A at hy
  rw [← hfe,hf y A (U,V),hf y A A,Real.sqrt_mul_self hy.le,mul_div_cancel_left₀ _ hy.ne']

end AncientKRF.TwoPlanes
end
