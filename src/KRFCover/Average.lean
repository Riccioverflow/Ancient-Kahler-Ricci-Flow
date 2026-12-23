import Mathlib.Analysis.Normed.Affine.MazurUlam
import DifferentialGeometry.Geometry.Metric.Pullback.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.EuclideanBall

/-! # The barycenter of a finite Euclidean orbit -/
noncomputable section
open Bundle Manifold Function
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF.Cover
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem orbit_average (f : V ≃ᵢ V) (p : V) {d : ℕ} (hd : 0 < d)
    (hp : f^[d] p = p) :
    f ((d:ℝ)⁻¹ • ∑ i ∈ Finset.range d, f^[i] p) =
      (d:ℝ)⁻¹ • ∑ i ∈ Finset.range d, f^[i] p := by
  let u := fun i => f^[i] p
  have hs : (∑ i ∈ Finset.range d, f (u i)) = ∑ i ∈ Finset.range d, u i := by
    have h := Finset.sum_range_succ' u d
    rw [Finset.sum_range_succ] at h
    have he (i) : u (i+1) = f (u i) := iterate_succ_apply' f i p
    rw [show u d = u 0 from hp] at h
    simp only [he] at h
    exact add_right_cancel h.symm
  let S := ∑ i ∈ Finset.range d, u i
  have hL : f.toRealLinearIsometryEquiv S = S - (d:ℝ) • f 0 := by
    unfold S
    rw [map_sum]
    simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply,Finset.sum_sub_distrib,hs,
      Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have h := f.toRealLinearIsometryEquiv.map_smul (d:ℝ)⁻¹ S
  rw [hL,IsometryEquiv.toRealLinearIsometryEquiv_apply,smul_sub,inv_smul_smul₀ hd'] at h
  exact sub_left_inj.mp h

theorem euclidean_fixed {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {ψ : W ≃ₘ[ℝ] W}
    (hi : pullbackMetricCross (euclideanMetric (E := W)) ψ = euclideanMetric (E := W))
    {d : ℕ} (hd : 0 < d) (hp : ψ^[d] 0 = 0) : ∃ z, ψ z = z := by
  have he : Isometry ψ := by
    intro x y
    have h := Metric.Pullback.Diffeomorph.pullbackMetric_edist
      (euclideanMetric (E := W)) ψ x y
    rw [Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric] at hi
    rw [hi,riemannianEDistOf_euclideanMetric,riemannianEDistOf_euclideanMetric] at h
    exact h.symm
  let f : W ≃ᵢ W := ⟨ψ.toEquiv,he⟩
  exact ⟨_,orbit_average f 0 hd hp⟩

end AncientKRF.Cover
end
