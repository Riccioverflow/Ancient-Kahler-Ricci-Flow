import KRFJets.Pair
import KRFJets.Minimum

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

namespace Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)

open Filter Set
open scoped Topology
variable [SigmaCompactSpace M] {a b t ε L c K : ℝ} {ρ φ : ℝ → M → ℝ} {p : M}

theorem dominates (h : EternalKappaSolution S J κ) (he : 0 < ε) (ht : a < t)
    (x : M) (hφ : ρ t x ≤ φ t x)
    {A B C : ℝ → TF 1} (hr : ∀ r, Rot J (A r) (C r))
    (hn : ∀ w z, 0 ≤ (system h a).test ρ ε L a t x w z) :
    0 ≤ combined S ε L a φ A B C t x := by
  rw [combined_eq h ε L a φ hr ht]
  let w := up (S.metric t) (A t) x
  let z := up (S.metric t) (B t) x
  refine (hn w z).trans ?_
  have hδ : 0 ≤ deltaFactor ε L a t := by unfold deltaFactor psi; positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hφ hδ) le_rfl)
    (((system h a).euclidean t x).nonneg w))

theorem excludes (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    (s : TestSystem.Slab E (system h a) ρ ε L a b c)
    (hc : 2 * (Module.finrank ℝ E : ℝ) ≤ c) (hk : 0 ≤ K)
    (hl : 27 * (Module.finrank ℝ E : ℝ) * c + 2*c < L-K)
    (ht : t ∈ Ioc a b) (x : M) (w v : TangentSpace I x)
    (hs : Support S ρ K t x φ) :
    ¬ (system h a).FirstTouch ρ ε L a t x w v := by
  intro touch
  obtain ⟨e,he,hh⟩ := geometric_strict h hp s hc hk hl ht x w v touch
  obtain ⟨A,B,C,k,k',hr⟩ := paired_jets (h.kahler t) x t (t-a) w v
  have j := combined_jet h ht.1 x e he k k' touch.1 ε L hs.jet
  have pos := hh _ hs.lower
  rw [hs.eq] at j
  apply pos.not_ge
  apply j.minimum
  · rw [combined_eq h ε L a φ hr ht.1,up_unique _ _ _ w k.left,up_unique _ _ _ v k.right,
      TestSystem.test,hs.eq]
    exact touch.2.1.zero
  · filter_upwards [hs.spatial] with y hy
    exact dominates h s.he ht.1 y hy hr (touch.2.2 t ⟨ht.1,le_rfl⟩ y)
  · filter_upwards [hs.past,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with r hy hrt har
    exact dominates h s.he har x hy hr (touch.2.2 r ⟨har,le_of_lt hrt⟩ x)

end Harnack.Jets
end AncientKRF
