import FullKRF.RealScalar

/-! # The Ricci kernel lies in curvature nullity -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {T : V → V → V → V → ℝ}

theorem mixed_zero (ha : IsAlgCurvForm T) (hp : ∀ v w, 0 ≤ T v w v w)
    {v a : V} (h : T v a v a = 0) (b : V) : T v a b a = 0 := by
  have q (r : ℝ) : 0 ≤ T b a b a * (r*r) + 2*T v a b a * r + 0 := by
    have hr := hp (r • b + v) a
    rw [ha.add_left,ha.smul_left,ha.add_three,ha.add_three,
      ha.pair_swap b a (r • b) a,ha.pair_swap v a (r • b) a,
      ha.smul_left,ha.smul_left,h,ha.pair_swap b a v a] at hr
    linarith only [hr]
  have hd := discrim_le_zero q
  unfold discrim at hd
  nlinarith only [hd]

theorem nullity_of_zero_trace (ha : IsAlgCurvForm T) (hp : ∀ v w, 0 ≤ T v w v w)
    {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ V) (v : V)
    (hz : ∑ i, T v (e i) v (e i) = 0) (a b c : V) : T v a b c = 0 := by
  have diag (w : V) : T v w v w = 0 := by
    let L : V →ₗ[ℝ] ℝ := {
      toFun := fun z => T z v w v
      map_add' := fun _ _ => ha.add_left _ _ _ _ _
      map_smul' := fun _ _ => ha.smul_left _ _ _ _ _ }
    have h : L = 0 := by
      apply e.ext
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hp v (e j))).mp hz i (Finset.mem_univ _)
      apply mixed_zero ha hp (v := e i) (a := v)
      rw [ha.anti_first,ha.anti_last v (e i) (e i) v,hi,neg_zero,neg_zero]
    rw [ha.anti_first,ha.anti_last w v v w,neg_neg]
    change L w = 0
    rw [h]
    rfl
  have eq (x y z : V) : T v x y z + T v z y x = 0 := by
    have ht := mixed_zero ha hp (diag (x+z)) y
    rw [ha.add_two,ha.add_four,ha.add_four,
      mixed_zero ha hp (diag x),mixed_zero ha hp (diag z)] at ht
    linarith only [ht]
  linarith only [ha.bianchi v a b c,ha.pair_swap a b v c,ha.anti_first b v a c,
    eq a b c,eq b a c,ha.anti_last v c b a]

end Algebra

omit [SigmaCompactSpace M] in
theorem PIC2.rm_zero_of_ricci_zero (x : M) (h : PIC2 (paperRm G x))
    {v : TangentSpace (𝓡 n) x} (hz : ricciTensor G x v v = 0) (a b c : TangentSpace (𝓡 n) x) :
    paperRm G x v a b c = 0 := by
  have hr : RealPropagation.RicNonneg G x := h.ricci x
  obtain ⟨e,_,he,_,_,_⟩ := hr.eigenframe
  have ha := Eternal.algebraic G x
  apply nullity_of_zero_trace ha (h.plane ha) e
  rw [sectional_trace G x v e he,metricRicciAt_apply_eq_ricciTensor,hz]

end Paper
end AncientKRF
end
