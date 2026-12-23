import KRFTailLimit.End
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}


namespace Infinity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter Harnack Harnack.Height
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} [SigmaCompactSpace M] [ConnectedSpace M]
  {h : EternalKappaSolution S J κ}

/-- The time derivative can be made small at the same points at which the
scalar approaches the upper level. The buffer in distance is essential
since the metric at the mean-value time need not be the initial one. -/
theorem slow_point (d : Steady.Reduction S h p) (peak : ScalarPeak S p)
    (z : Nondecay S p) {ε : ℝ} (he : 0 < ε) (a : ℝ) :
    ∃ t : ℝ, a ≤ t ∧ ∃ x, a ≤ radius S p t x ∧
      level S p - ε < S.scalar t x ∧ deriv (fun s => S.scalar s x) t < 2*ε := by
  obtain ⟨b,hb⟩ := tail_upper peak (lt_add_of_pos_right (level S p) he)
  let m := max a b
  let q := max m (Real.exp 1 * m)
  obtain ⟨hn,hq⟩ := (levels d peak z).2.2 q
  obtain ⟨_,⟨s,hs,x,hx,rfl⟩,hr⟩ :=
    exists_lt_of_lt_csSup hn ((sub_lt_self _ he).trans_le hq)
  have ms : m ≤ s := le_trans (le_max_left _ _) hs
  have far (u : ℝ) (hu : u ∈ Icc s (s+1)) : m ≤ radius S p u x := by
    have hu' : |s-u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have hn : 0 ≤ radius S p u x := ENNReal.toReal_nonneg
    exact le_of_mul_le_mul_left
      ((le_trans (le_max_right _ _) hx).trans ((radius_compare h peak p x s u).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu') hn))) (Real.exp_pos _)
  have hd : Differentiable ℝ (fun u => S.scalar u x) :=
    fun u => (Minimum.scalar_jet h u x).eqn.1.differentiableAt
  obtain ⟨t,ht,heq⟩ := exists_deriv_eq_slope (fun u => S.scalar u x) (lt_add_one s)
    hd.continuous.continuousOn hd.differentiableOn
  have ht' := ht.1.le
  refine ⟨t, (le_max_left _ _).trans (ms.trans ht'), x,
    (le_max_left _ _).trans (far t (Ioo_subset_Icc_self ht)),
    hr.trans_le (Strong.monotone_scalar h d.toEquality.toSharp x ht'), ?_⟩
  have htop := hb (s+1) ((le_max_right _ _).trans (ms.trans (lt_add_one s).le)) x
    ((le_max_right _ _).trans (far (s+1) ⟨(lt_add_one s).le,le_rfl⟩))
  rw [heq,show s+1-s = 1 by ring,div_one]
  linarith

end Infinity
end AncientKRF
