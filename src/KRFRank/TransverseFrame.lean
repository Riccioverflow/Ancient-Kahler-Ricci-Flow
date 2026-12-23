import KRFRank.LineFrame

/-! # A frame containing a complex line and a prescribed transverse direction -/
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

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem through_transverse (hk : IsKahler g J) (hu : g.inner x u u = 1)
    (hv : g.inner x v v = 1) (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0) :
    ∃ (f : Module.Basis (Fin Rk) ℝ (TangentSpace I x)) (i j a : Fin Rk),
      (∀ s t, g.inner x (f s) (f t) = if s = t then 1 else 0) ∧
      f i = u ∧ f j = J x u ∧ f a = v := by
  obtain ⟨b,i,j,_,hb,hi,hj'⟩ := through_line hk hu
  have h : ∃ a, g.inner x (b a) v ≠ 0 := by
    by_contra! hn
    have h₀ := orth_coordinates b hb v
    simp only [hn,zero_smul,Finset.sum_const_zero] at h₀
    simp [← h₀] at hv
  obtain ⟨a,ha⟩ := h
  have hai : a ≠ i := by rintro rfl; exact ha (hi ▸ ho)
  have haj : a ≠ j := by rintro rfl; exact ha (hj' ▸ hj)
  obtain ⟨R,hR,hr,hfix⟩ := match_unit (show g.inner x (b a) (b a) = 1 by simp [hb]) hv
  have h₀ (s t) : g.inner x (R (b s)) (R (b t)) = if s = t then 1 else 0 :=
    (hr _ _).trans (hb s t)
  obtain ⟨f,hf⟩ := orth_frame_basis (g := g) (fun s => R (b s)) h₀
  refine ⟨f,i,j,a,by rw [hf]; exact h₀,?_,?_,by rw [hf]; exact hR⟩
  · rw [hf]
    exact (hfix (b i) (by simp [hb,hai]) (by rw [hi,g.symm,ho])).trans hi
  rw [hf]
  exact (hfix (b j) (by simp [hb,haj]) (by rw [hj',g.symm,hj])).trans hj'


end AncientKRF.TwoPlanes
end
