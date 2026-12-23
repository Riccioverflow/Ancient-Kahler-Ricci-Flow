import KRFRank.HolTraceGeneral

/-! # Orthogonal frames containing a complex line -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]

theorem through_pair (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (ho : g.inner x u v = 0) :
    ∃ (f : Module.Basis (Fin Rk) ℝ (TangentSpace I x)) (i j : Fin Rk), i ≠ j ∧
      (∀ s t, g.inner x (f s) (f t) = if s = t then 1 else 0) ∧ f i = u ∧ f j = v := by
  obtain ⟨b,i,hb,hi⟩ := through_unit hu
  have h : ∃ j, g.inner x (b j) v ≠ 0 := by
    by_contra! hn
    have h₀ := orth_coordinates b hb v
    simp only [hn,zero_smul,Finset.sum_const_zero] at h₀
    simp [← h₀] at hv
  obtain ⟨j,hj⟩ := h
  have hij : i ≠ j := by rintro rfl; exact hj (hi ▸ ho)
  obtain ⟨R,hR,hr,hfix⟩ := match_unit (show g.inner x (b j) (b j) = 1 by simp [hb]) hv
  have h₀ (s t) : g.inner x (R (b s)) (R (b t)) = if s = t then 1 else 0 :=
    (hr _ _).trans (hb s t)
  obtain ⟨f,hf⟩ := orth_frame_basis (g := g) (fun s => R (b s)) h₀
  refine ⟨f,i,j,hij,by rw [hf]; exact h₀,?_,by rw [hf]; exact hR⟩
  rw [hf]
  exact (hfix (b i) (by simp [hb,hij.symm]) (by rw [hi,g.symm,ho])).trans hi

theorem line_orth (hk : IsKahler g J) (u : TangentSpace I x) : g.inner x u (J x u) = 0 := by
  have h := hk.orthogonal x u (J x u)
  rw [hk.square,map_neg,g.symm x (J x u) u] at h
  linarith only [h]

theorem through_line (hk : IsKahler g J) (hu : g.inner x u u = 1) :
    ∃ (f : Module.Basis (Fin Rk) ℝ (TangentSpace I x)) (i j : Fin Rk), i ≠ j ∧
      (∀ s t, g.inner x (f s) (f t) = if s = t then 1 else 0) ∧ f i = u ∧ f j = J x u :=
  through_pair hu ((hk.orthogonal x u u).trans hu) (line_orth hk u)


end AncientKRF.TwoPlanes
end
