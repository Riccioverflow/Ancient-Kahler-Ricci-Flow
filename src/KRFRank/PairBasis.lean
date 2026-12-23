import KRFRank.PlaneOperator

/-! # Extending a real unit vector to an adapted frame -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF.TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {x : M} {e : Fin 4 → TangentSpace I x}


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem unit_scale {v : TangentSpace I x} (hv : v ≠ 0) (g : SmoothRiemannianMetric I M) :
    ∃ a : ℝ, 0 < a ∧ g.inner x (a • v) (a • v) = 1 := by
  let r := Real.sqrt (g.inner x v v)
  have hr : 0 < r := Real.sqrt_pos.mpr (g.pos _ v hv)
  have he : r^2 = g.inner x v v := Real.sq_sqrt (g.pos _ v hv).le
  refine ⟨r⁻¹,inv_pos.mpr hr,?_⟩
  simp only [map_smul,smul_apply,smul_eq_mul,← he]
  field_simp

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem extend_unit (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    {u : TangentSpace I x} (hu : g.inner x u u = 1) :
    ∃ v, Adapted g J x ![u,J x u,v,J x v] := by
  let l := (g.inner x u).toLinearMap
  let L := l.prod (l.comp (J x))
  have hh : ¬ Function.Injective L := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    change Module.finrank ℝ E ≤ Module.finrank ℝ (ℝ × ℝ) at h
    simp [hd,Module.finrank_prod] at h
  rw [injective_iff_map_eq_zero] at hh
  push Not at hh
  obtain ⟨v,hv,hv'⟩ := hh
  have ho : g.inner x u v = 0 := congrArg Prod.fst hv
  have ho' : g.inner x u (J x v) = 0 := congrArg Prod.snd hv
  obtain ⟨a,_,ha⟩ := unit_scale hv' g
  exact ⟨a • v,adapted hk hu ha (by simp [ho]) (by simp [ho'])⟩

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem exists_adapted (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4) (x : M) :
    ∃ e, Adapted g J x e := by
  let : Nontrivial (TangentSpace I x) :=
    show Nontrivial E from Module.finrank_pos_iff.mp (show 0 < Module.finrank ℝ E by omega)
  obtain ⟨u,hu⟩ := exists_ne (0 : TangentSpace I x)
  obtain ⟨a,_,ha⟩ := unit_scale hu g
  obtain ⟨v,hv⟩ := extend_unit hk hd ha
  exact ⟨_,hv⟩

end AncientKRF.TwoPlanes
end
