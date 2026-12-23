import KRFControl.Energy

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

variable [SigmaCompactSpace M] {a b t ε L C K : ℝ} {ρ : ℝ → M → ℝ}
  {p : M}

/-- At a first zero, the sum of the two exact Hamilton reactions and the
weight contribution is strictly positive in a suitable orthonormal basis.
The equation for the test jets is a separate analytic step. -/
theorem geometric_strict (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    (s : TestSystem.Slab E (system h a) ρ ε L a b C)
    (hc : 2*(N:ℝ) ≤ C) (hk : 0 ≤ K) (hl : 27*(N:ℝ)*C+2*C < L-K)
    (ht : t ∈ Set.Ioc a b) (x : M) (w z : TangentSpace I x)
    (touch : (system h a).FirstTouch ρ ε L a t x w z) :
    ∃ e : Module.Basis Idx ℝ (TangentSpace I x),
      (∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ r : ℝ, -K * ρ t x ≤ r →
        0 < reactionAt S (clock a t) x e w z + reactionAt S (clock a t) x e (J x w) z +
          weightHeat ε L a t (ρ t x) r ((S.metric t).inner x z z)
            (jetEnergy (S.metric t) x e (t-a)) := by
  obtain ⟨e,he,hh⟩ := energy_frame h hp t x (t-a)
  refine ⟨e,he,?_⟩
  intro r hr
  have ht' : (clock a t).time ∈ (RealTimeInterval.univ 0).regular := Set.mem_univ _
  rw [reactionAt_eq S (clock a t) h.solution ht' (h.kahler t),
      reactionAt_eq S (clock a t) h.solution ht' (h.kahler t)]
  have hc' := hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hl' : 27 * (Fintype.card Idx : ℝ) * C + 2*C < L-K := by
    simpa only [Fintype.card_fin] using hl
  exact s.strict ht touch (system_compatible h a t x) e he (frame_skew (h.kahler t) x e he)
    (frame_represents _ x e he w) (frame_represents _ x e he (J x w))
    (frame_represents _ x e he z) hc' hk hr hl'

end Harnack
end AncientKRF
