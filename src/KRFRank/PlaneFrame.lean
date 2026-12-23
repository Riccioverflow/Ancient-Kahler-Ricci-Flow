import KRFSplitting.RicciNull
import KRFRank.PlaneAlgebra

/-! # Real orthonormal frames adapted to two orthogonal complex lines -/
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

set_option maxHeartbeats 900000

variable {x : M} {e : Fin 4 → TangentSpace I x}

structure Adapted (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (e : Fin 4 → TangentSpace I x) : Prop where
  orth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0
  first : e 1 = J x (e 0)
  second : e 3 = J x (e 2)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem adapted (hk : IsKahler g J) {u v : TangentSpace I x}
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (ho : g.inner x u v = 0) (ho' : g.inner x u (J x v) = 0) :
    Adapted g J x ![u,J x u,v,J x v] := by
  have he (a b : TangentSpace I x) : g.inner x (J x a) b = -g.inner x a (J x b) := by
    have h := hk.orthogonal x a (J x b)
    rw [hk.square,map_neg] at h
    linarith only [h]
  have hz (a : TangentSpace I x) : g.inner x a (J x a) = 0 := by
    linarith only [he a a,g.symm x (J x a) a]
  have hj : g.inner x (J x u) v = 0 := by rw [he,ho',neg_zero]
  refine ⟨?_,rfl,rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hu,hv,ho,ho',hj,hz,hk.orthogonal,g.symm x v u,g.symm x v (J x u),
      g.symm x (J x v) u,g.symm x (J x v) v,g.symm x (J x u) u]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem Adapted.coordinates (h : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (z : TangentSpace I x) :
    g.inner x (e 0) z • e 0 + g.inner x (e 1) z • e 1 +
      g.inner x (e 2) z • e 2 + g.inner x (e 3) z • e 3 = z := by
  have hc (a : Fin 4 → ℝ) (i : Fin 4) : g.inner x (e i) (∑ j, a j • e j) = a i := by
    simp [map_sum,map_smul,smul_eq_mul,h.orth]
  have hi : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    rw [← hc a i,ha,map_zero]
  have hdim : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    exact hd.symm
  let b := basisOfLinearIndependentOfCardEqFinrank hi hdim
  have hr : ∑ j, b.repr z j • e j = z := by
    simpa only [b,coe_basisOfLinearIndependentOfCardEqFinrank] using b.sum_repr z
  have he (i : Fin 4) : g.inner x (e i) z = b.repr z i :=
    (congrArg (g.inner x (e i)) hr.symm).trans (hc _ i)
  rw [Fin.sum_univ_four] at hr
  simp only [he,hr]

end AncientKRF.TwoPlanes
end
