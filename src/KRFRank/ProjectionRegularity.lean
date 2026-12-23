import KRFRank.ProjectionRadial
import KRFRank.ProjectionTensor
import DifferentialGeometry.Geometry.Metric.Evaluation

/-! # Smoothness of the projection form from a radial frame -/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem projection_components (J : TangentJ I M) (c : ℝ) {f : Fin Rk → TangentSpace I x}
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    g.inner x (maxProjection g J c x u) v =
      ∑ j, ∑ i, g.inner x (f j) v * (g.inner x (f i) u *
        g.inner x (maxProjection g J c x (f i)) (f j)) := by
  have hi : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (g.inner x (f i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,hf] using hh
  have hdim : Fintype.card (Fin Rk) = Module.finrank ℝ (TangentSpace I x) := Fintype.card_fin _
  let b := basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have hb : ⇑b = f := coe_basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by rwa [hb]
  have hc (w : TangentSpace I x) : ∑ i, g.inner x (f i) w • f i = w := by
    simpa only [hb] using orth_coordinates b ho w
  conv_lhs => rw [← hc u,← hc v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]

variable [CompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]

theorem MaxFamily.projection_smooth (h : MaxFamily g J c) (U V : SmoothField I M) :
    ContMDiff I Iᵣ ∞ (fun y => g.inner y (maxProjection g J c y (U y)) (V y)) := by
  intro x
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  obtain ⟨X,hX⟩ := h.radial_frame x e he
  let C := fun i j => g.inner x (maxProjection g J c x (e i)) (e j)
  have hs : ContMDiff I Iᵣ ∞ (fun y => ∑ j, ∑ i, g.inner y (X j y) (V y) *
      (g.inner y (X i y) (U y) * C i j)) := by
    apply contMDiff_finsetSum
    intro j _
    apply contMDiff_finsetSum
    intro i _
    exact (Metric.contMDiff_metric_inner g (X j) V).mul
      ((Metric.contMDiff_metric_inner g (X i) U).mul contMDiff_const)
  refine (hs x).congr_of_eventuallyEq ?_
  filter_upwards [hX] with y hy
  rw [projection_components J c (f := fun i => X i y) (fun i j => (hy i j).1)]
  simp only [fun i j => (hy i j).2,C]
  rfl


end AncientKRF.TwoPlanes
end
