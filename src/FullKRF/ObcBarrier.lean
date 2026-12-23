import FullKRF.ObcReciprocal

/-! # A scalar barrier from a lower support for the distance cutoff -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set Harnack Harnack.Jets Harnack.Height
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Family
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {x : M} {f k : ℝ → M → ℝ}
  {a b c t A D L : ℝ}

theorem slope_scale {w : M → ℝ} (hf : Regular g x w) (d : ℝ) :
    slopeSq g (fun y => d * w y) x = d^2 * slopeSq g w x := by
  have h : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun _ : M => d) x := mdifferentiableAt_const
  simp only [slopeSq,gradientFun_mul _ h hf.first.self_of_nhds,gradientFun_const,
    smul_zero,add_zero,map_smul,smul_apply,smul_eq_mul]
  ring

theorem lower_heat {u q v z : ℝ} (hu : 0 < u) (hq : 0 < q) (hq' : q ≤ 1)
    (hA : 0 ≤ A) (hv : v ≤ A) (hz : z ≤ 16 * D^2) (h : u * (2*A + 128*D^2) ≤ 1) :
    -(4 / (u*q^2))^2 / 2 ≤
      -4 / (u*q^2)^2 * (1*q^2 + u*(2*q*v-2*z)) -
        8 / (u*q^2)^3 * (u^2 * (4*q^2*z)) := by
  have h₁ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hv hq.le).trans (mul_le_of_le_one_left hA hq')) hu.le
  have h₂ := mul_le_mul_of_nonneg_left hz hu.le
  have h₃ := pow_le_one₀ hq.le hq' (n := 2)
  field_simp
  linarith only [h₁,h₂,h₃,h,mul_nonneg hu.le (sq_nonneg D)]

theorem barrier_heat (hf : ScalarJet S t x f c) (hu : a < t)
    (hq : 0 < f t x) (hq' : f t x ≤ 1) (hA : 0 ≤ A)
    (hv : c ≤ A) (hz : slopeSq (S.metric t) (f t) x ≤ 16 * D^2)
    (h : (t-a) * (2*A + 128*D^2) ≤ 1) :
    let l := fun s y => 4 / ((s-a)*(f s y)^2)
    ScalarJet S t x l (heat S t x l) ∧ -(l t x)^2 / 2 ≤ heat S t x l := by
  have h₁ := (square hf).weight (fun s => s-a) ((hasDerivAt_id' t).sub_const a)
  have hp : 0 < (t-a)*(f t x)^2 := mul_pos (sub_pos.mpr hu) (by positivity)
  have h₂ := reciprocal h₁ hp
  rw [slope_scale (square hf).reg, square_slope hf.reg] at h₂
  refine ⟨⟨h₂.reg,h₂.eqn.1,rfl⟩,?_⟩
  change -(4 / ((t-a)*(f t x)^2))^2 / 2 ≤ _
  rw [h₂.eqn.2]
  exact lower_heat (sub_pos.mpr hu) hq hq' hA hv hz h

end AncientKRF.Paper.Orthogonal
end
