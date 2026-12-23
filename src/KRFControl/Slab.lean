import KRFControl.Coefficients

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

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

omit [BoundarylessManifold I M] in
theorem shi (h : EternalKappaSolution S J κ) {a b : ℝ} (hab : a ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc a b, ∀ x, Coeff (S.metric t) x B := by
  obtain ⟨K,_,hr⟩ := h.bounded
  have hK (t : ℝ) (_ : t ∈ Set.Icc (a-1) b) (x : M) :
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K^2 := by
    have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr t x) 2
    rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at q
    exact q
  obtain ⟨B,hb,ch⟩ := hamilton_unshifted_coefficients_bound_on_slab S h.solution
    (sub_lt_self a one_pos) hab (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (h.complete _) (sq_nonneg K) hK
  refine ⟨B,hb,fun t ht x => ⟨fun e he => ?_⟩⟩
  have c := ch t ht x e he
  simp only [pForm_eval,mBar_eval,hamiltonPAt_apply]
  exact c

/-- Uniform control on a buffered slab for the actual eternal solution. -/
theorem system_bounds (h : EternalKappaSolution S J κ) {a b : ℝ} (hab : a ≤ b) :
    ∃ C : ℝ, 2*(N:ℝ) ≤ C ∧ 0 ≤ C ∧ ∀ t ∈ Set.Ioc a (b+1), ∀ x,
      TestBounds ((system h a).D t x) (J x) (ip (S.metric t) x) (t-a)⁻¹ C := by
  obtain ⟨K,hk,hr⟩ := h.bounded
  obtain ⟨B,hb,hc⟩ := shi h (a := a) (b := b+1) (by linarith)
  have h0 : 0 ≤ size N K B := by unfold size; positivity
  refine ⟨8 * size N K B,?_,by positivity,?_⟩
  · have h1 : (N:ℝ) ≤ size N K B := by
      unfold size
      linarith only [show 0 ≤ (N:ℝ)^2 * B + (N:ℝ)^3 * B +
        (N:ℝ)^4 * K + N*((N:ℝ)^4*K) + 1 by positivity]
    linarith
  · intro t ht x
    exact (point_bounds h ht.1 x hk hb (hr t x) (hc t ⟨ht.1.le,ht.2⟩ x)).tests
      (inv_nonneg.mpr (sub_nonneg.mpr ht.1.le)) (euclidean (h.kahler t) x)
      (system_compatible h a t x) (system_nonneg h a t x)

end Harnack
end AncientKRF
