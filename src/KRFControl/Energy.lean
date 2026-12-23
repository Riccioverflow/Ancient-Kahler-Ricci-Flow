import KRFControl.Slab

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

namespace Harnack
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)

open ContinuousLinearMap

/-- Squared norm of Ric + g/(2τ), in the orthonormal frame used in the test. -/
def jetEnergy (g : SmoothRiemannianMetric I M) (x : M)
    (e : Idx → TangentSpace I x) (τ : ℝ) : ℝ :=
  ∑ i, ∑ j, (ricciTensor g x (e i) (e j) +
    (1 / (2*τ)) * g.inner x (e i) (e j))^2

omit [CompleteSpace E] [I.Boundaryless] in
theorem energy_eq (g : SmoothRiemannianMetric I M) (x : M)
    (e : Idx → TangentSpace I x) (u : Idx → ℝ)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hu : ∀ i, ricEndoRaisedFib g x (e i) = u i • e i) (τ : ℝ) :
    jetEnergy g x e τ = ∑ i, (u i + τ⁻¹ / 2)^2 := by
  unfold jetEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [← inner_ricEndoRaisedFib, hu, map_smul, smul_apply,he,ite_eq_left rfl,smul_eq_mul]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · intro j _ h
    rw [← inner_ricEndoRaisedFib, hu, map_smul, smul_apply,he,ite_eq_right (Ne.symm h),smul_eq_mul]
    ring
  · simp

variable [SigmaCompactSpace M]

theorem energy_frame (h : EternalKappaSolution S J κ) {p : M} (hp : ScalarPeak S p)
    (t : ℝ) (x : M) (τ : ℝ) :
    ∃ e : Module.Basis Idx ℝ (TangentSpace I x),
      (∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0) ∧
        jetEnergy (S.metric t) x e τ ≤ 2*(N:ℝ)*(1+τ⁻¹^2) := by
  obtain ⟨e,u,he,hu,hn,htr⟩ := (h.kahler t).ricci_eigenframe x (h.bk t x)
  refine ⟨e,he,?_⟩
  rw [energy_eq _ _ _ u he hu]
  have hr : metricScalarAt (S.metric t) x ≤ 1 := by
    simpa only [metricScalarAt,SolutionFamily.scalar_apply,SolutionFamily.ricciAt] using
      (hp.bounds t x).2
  calc
    _ ≤ ∑ _i : Idx, 2 * (1+τ⁻¹^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have b : u i ≤ 1 :=
        (Finset.single_le_sum (f := u) (fun j _ => hn j) (Finset.mem_univ i)).trans
          (htr.trans_le hr)
      nlinarith only [hn i,b,sq_nonneg (τ⁻¹),sq_nonneg (u i-τ⁻¹/2),mul_nonneg
        (sub_nonneg.mpr b) (show 0 ≤ 1 + u i by linarith [hn i])]
    _ = _ := by simp; ring

end Harnack
end AncientKRF
