import KRFRank.SplitKernel
import KRFRank.RankOneRoot

/-! # The rank-one kernel acting on smooth test vector fields -/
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


def testKernel (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M)
    (A B : VF × VF) : ℝ :=
  splitKernel g J x (A.1 x) (A.2 x) (B.1 x) (B.2 x)

omit [I.Boundaryless] in
theorem ricci_smooth_eval (g : SmoothRiemannianMetric I M) (U V : VF) :
    ContMDiff I ℝ₁ ∞ (fun y => ricciTensor g y (U y) (V y)) := by
  let A := ![U,V]
  have he (y : M) : (fun i => A i y) = vec2 (I := I) (U y) (V y) := by
    funext i; fin_cases i <;> rfl
  have h := tensor0SField_eval_smooth_slots_contMDiffAt (metricRicci g) A
  simp only [he,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] at h
  exact h

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem paper_smooth_eval (g : SmoothRiemannianMetric I M) (U V Z W : VF) :
    ContMDiff I ℝ₁ ∞ (fun y => paperRm g y (U y) (V y) (Z y) (W y)) := by
  let A := ![U,V,Z,W]
  have he (y : M) : (fun i => A i y) = vec4 (I := I) (U y) (V y) (Z y) (W y) := by
    funext i; fin_cases i <;> rfl
  have h : ContMDiff I ℝ₁ ∞ (fun y => metricRm04 g y (fun i => A i y)) :=
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g) A
  simp only [he] at h
  exact h.neg

theorem ProductSlice.smooth_testKernel (h : ProductSlice g J) (A B : VF × VF) :
    ContMDiff I ℝ₁ ∞ (fun y => testKernel g J y A B) := by
  let j (V : VF) : VF := ⟨fun y => J y (V y),h.kahler.smooth V V.contMDiff⟩
  have hd : ContMDiff I ℝ₁ ∞ (density g) :=
    ((metricScalar_smooth g).pow 2).sub
      (contMDiff_const.mul (normSq0S_smooth g (metricRicci g)))
  exact (((contMDiff_const.mul (metricScalar_smooth g)).mul
    (paper_smooth_eval g A.1 (j A.2) B.1 (j B.2))).sub
    ((contMDiff_const.mul (ricci_smooth_eval g A.1 A.2)).mul
      (ricci_smooth_eval g B.1 B.2))).div₀ hd fun y => (h.density_pos y).ne'

theorem ProductSlice.test_rank (h : ProductSlice g J) : RankOne (testKernel g J) := by
  refine ⟨fun A B => (h.smooth_testKernel A B).continuous,fun y => ?_,fun y => ?_⟩
  · obtain ⟨e,he,_⟩ := h.split y
    obtain ⟨U,hU⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) y (e 0)
    refine ⟨(U,U),?_⟩
    change 0 < splitKernel g J y (U y) (U y) (U y) (U y)
    rw [hU,h.split_kernel he,he.toAdapted.contrast_first,one_mul]
    exact zero_lt_one
  obtain ⟨e,he,_⟩ := h.split y
  exact ⟨fun A => contrast g y e (A.1 y) (A.2 y),fun A B => h.split_kernel he _ _ _ _⟩

end AncientKRF.TwoPlanes
end
