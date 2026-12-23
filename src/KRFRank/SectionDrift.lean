import KRFRank.SectionValue

/-! # Derivatives of the overlap and Ricci drift at a constrained maximum -/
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

open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology
variable [SigmaCompactSpace M] {F : AncientFlow I M} {t a c : ℝ}


theorem squares_zero_deriv {f j : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f t) (hj : DifferentiableAt ℝ j t)
    (h₁ : f t = 0) (h₂ : j t = 0) :
    HasDerivAt (fun s => f s ^ 2 + j s ^ 2) 0 t := by
  refine ((hf.hasDerivAt.pow 2).add (hj.hasDerivAt.pow 2)).congr_deriv ?_
  norm_num [h₁,h₂]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem overlap_time (F : AncientFlow I M) (ht : t < 0)
    (ho : (F.S.metric t).inner x u v = 0) (hi : (F.S.metric t).inner x u (J x v) = 0) :
    HasDerivAt (fun s => overlap (F.S.metric s) J x u v) 0 t :=
  squares_zero_deriv ((F.equation t ht.le x u v).hasDerivAt (Iic_mem_nhds ht)).differentiableAt
    ((F.equation t ht.le x u (J x v)).hasDerivAt (Iic_mem_nhds ht)).differentiableAt ho hi

omit [SigmaCompactSpace M] [I.Boundaryless] [CompleteSpace E] in
theorem overlap_ric (ho : g.inner x u v = 0) (hi : g.inner x u (J x v) = 0) :
    HasDerivAt (fun s => overlap g J x (ricPath g x u s) (ricPath g x v s)) 0 0 := by
  unfold overlap
  apply squares_zero_deriv
  · simp only [ricPath,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    fun_prop
  · simp only [ricPath,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    fun_prop
  · simpa [ricPath] using ho
  · simpa [ricPath] using hi

omit [SigmaCompactSpace M] in
theorem value_drift (hk : IsKahler g J) (hc : 0 < c) (hw : weight g x u v = 1)
    (hm : testValue g J x u v = c)
    (hb : ∀ y z, testValue g J x y z ≤ c * weight g x y z ^ 2) :
    onPair J x u v (ricciDrift g x) = 2*(c-1)*rate g x u v := by
  have hd : HasDerivAt (fun t => weight g x (ricPath g x u t) (ricPath g x v t))
      (rate g x u v) 0 := (length_path g x u).add (length_path g x v)
  have hv := overlap_ric (value_orth hk hc hw hm hb) (value_orth_J hk hc hw hm hb)
  have he := ((pair_drift hk x u v).add ((hd.pow 2).sub (hv.const_mul 4))).sub
    ((hd.pow 2).const_mul c)
  have h0 (y : TangentSpace I x) : ricPath g x y 0 = y := by simp [ricPath]
  have hm' : IsLocalMax (fun t => testValue g J x (ricPath g x u t) (ricPath g x v t) -
      c * weight g x (ricPath g x u t) (ricPath g x v t) ^ 2) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [h0,h0,hw,hm,one_pow,mul_one,sub_self]
    exact sub_nonpos.mpr (hb _ _)
  have h := hm'.hasDerivAt_eq_zero he
  rw [h0,h0,hw] at h
  norm_num at h
  linarith only [h]

end AncientKRF.TwoPlanes
end
