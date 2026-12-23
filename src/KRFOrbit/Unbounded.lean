import KRFOrbit.Line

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

namespace Orbit
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Harnack Harnack.Steady Harnack.Minimum
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} {X : SmoothField I M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation

omit [CompleteSpace E] in
theorem escape {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hg : IsGeodesic g γ) (hn : mfderiv 𝓘(ℝ,ℝ) I γ 0 1 ≠ 0)
    (pos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor g x v v)
    {f : C^∞⟮I, M; ℝ⟯} (hf : gradientRicciSoliton g f 0)
    (K : Set M) (hK : IsCompact K) : ∃ t, γ t ∉ K := by
  let u := (f : M → ℝ) ∘ γ
  have du : ContDiff ℝ 2 u :=
    (contMDiff_iff_contDiff.mp (f.contMDiff.comp hγ)).of_le (by
      exact WithTop.coe_le_coe.mpr le_top)
  have dd (t : ℝ) : deriv (deriv u) t =
      -ricciTensor g (γ t) (mfderiv 𝓘(ℝ,ℝ) I γ t 1) (mfderiv 𝓘(ℝ,ℝ) I γ t 1) := by
    change (deriv^[2] ((f : M → ℝ) ∘ γ)) t = _
    rw [Comparison.Hessian.deriv2_comp_geo_at g f.contMDiff hγ (hg t),hess_eq hf]
  have nonpos (t : ℝ) : deriv (deriv u) t ≤ 0 := by
    rw [dd,neg_nonpos]
    by_cases h : mfderiv 𝓘(ℝ,ℝ) I γ t 1 = 0
    · simp [h]
    exact (pos _ _ h).le
  have neg : deriv (deriv u) 0 < 0 := (dd 0).trans_lt (neg_neg_of_pos (pos _ _ hn))
  obtain ⟨m,hm⟩ := (hK.image f.contMDiff.continuous).bddBelow
  obtain ⟨t,ht⟩ := free_line du nonpos neg m
  exact ⟨t,fun hm' => ht.not_ge (hm (mem_image_of_mem f hm'))⟩

end Orbit
end AncientKRF
