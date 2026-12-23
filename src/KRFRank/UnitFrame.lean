import KRFRank.FormSpectrum

/-! # An orthonormal basis through a prescribed unit tangent vector -/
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

theorem orth_frame_basis (b : Fin Rk → TangentSpace I x)
    (h : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    ∃ f : Module.Basis (Fin Rk) ℝ (TangentSpace I x), ⇑f = b := by
  have hi : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (g.inner x (b i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,h] using hh
  have hd : Fintype.card (Fin Rk) = Module.finrank ℝ (TangentSpace I x) := Fintype.card_fin _
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' b hi hd,
    coe_basisOfLinearIndependentOfCardEqFinrank' b hi hd⟩

omit [FiniteDimensional ℝ E] in
theorem match_unit (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) :
    ∃ R : TangentSpace I x → TangentSpace I x, R u = v ∧
      (∀ y z, g.inner x (R y) (R z) = g.inner x y z) ∧
      ∀ w, g.inner x u w = 0 → g.inner x v w = 0 → R w = w := by
  by_cases h : u = v
  · exact ⟨id,h,fun _ _ => rfl,fun _ _ _ => rfl⟩
  let a := u-v
  have hp : 0 < g.inner x a a := g.pos x a (sub_ne_zero.mpr h)
  let R := fun y : TangentSpace I x => y - (2*g.inner x a y / g.inner x a a) • a
  refine ⟨R,?_,?_,?_⟩
  · have he : 2*g.inner x a u / g.inner x a a = 1 := by
      rw [div_eq_iff hp.ne',one_mul]
      simp only [a,map_sub,sub_apply,hu,hv,g.symm x v u]
      ring
    dsimp only [R]
    rw [he,one_smul]
    exact sub_sub_cancel _ _
  · intro y z
    simp only [R,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,g.symm x y a]
    field_simp
    ring
  intro w hw hw'
  have he : g.inner x a w = 0 := by unfold a; rw [map_sub,sub_apply,hw,hw',sub_zero]
  simp [R,he]

theorem through_unit (hu : g.inner x u u = 1) :
    ∃ (f : Module.Basis (Fin Rk) ℝ (TangentSpace I x)) (i : Fin Rk),
      (∀ s t, g.inner x (f s) (f t) = if s = t then 1 else 0) ∧ f i = u := by
  have hn : u ≠ 0 := by intro hz; simp [hz] at hu
  let : Nontrivial (TangentSpace I x) := ⟨u,0,hn⟩
  let : NeZero (Module.finrank ℝ E) :=
    ⟨(Module.finrank_pos (R := ℝ) (M := TangentSpace I x)).ne'⟩
  let : NeZero (Module.finrank ℝ (TangentSpace I x)) :=
    ⟨(Module.finrank_pos (R := ℝ) (M := TangentSpace I x)).ne'⟩
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  have he : g.inner x (b 0) (b 0) = 1 := by simp [hb]
  obtain ⟨R,hR,hr,_⟩ := match_unit he hu
  have h₀ (i j : Fin Rk) : g.inner x (R (b i)) (R (b j)) = if i = j then 1 else 0 :=
    (hr _ _).trans (hb i j)
  obtain ⟨f,hf⟩ := orth_frame_basis (g := g) (fun i => R (b i)) h₀
  exact ⟨f,0,by rw [hf]; exact h₀,by rw [hf]; exact hR⟩


end AncientKRF.TwoPlanes
end
