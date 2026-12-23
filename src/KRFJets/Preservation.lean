import KRFJets.Exclude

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
variable [SigmaCompactSpace M] {a b K : ℝ} {ρ : ℝ → M → ℝ} {p : M}

structure Exhaustion (S : SolutionFamily (I := I) (M := M))
    (ρ : ℝ → M → ℝ) (K a b : ℝ) : Prop where
  hk : 0 ≤ K
  lower : ∀ t > a, ∀ x, 1 ≤ ρ t x
  compact : ∀ c d : ℝ, a < c → IsCompact
    {p : ℝ × M | p.1 ∈ Icc c b ∧ ρ p.1 p.2 ≤ d}
  cont : ∀ p : ℝ × M, p.1 ∈ Ioc a b →
    ContinuousAt (fun z : ℝ × M => ρ z.1 z.2) p
  support : ∀ t ∈ Ioc a b, ∀ x, ∃ φ, Support S ρ K t x φ

/-- The only remaining chart input is continuity of the actual geometric tests.
The bound on the second vector is arbitrary here. -/
structure ContinuousTests (h : EternalKappaSolution S J κ) (ρ : ℝ → M → ℝ) (a b : ℝ) : Prop where
  charts : ∀ ε L R : ℝ, ∀ p : ℝ × M, p.1 ∈ Ioc a b →
    ∃ e : ∀ x, E →ₗ[ℝ] TangentSpace I x, (∀ᶠ q in 𝓝 p, Function.Bijective (e q.2)) ∧
      ∀ y ∈ params E R,
        ContinuousAt (fun z : (ℝ × M) × (E × E × ℝ) =>
          localTest ((system h a).test ρ ε L a) (system h a).g e z.1 z.2) (p,y)
  past : ∀ ε L : ℝ, ∀ t ∈ Ioc a b, ∀ x w z, ContinuousWithinAt
    (fun s => (system h a).test ρ ε L a s x w z) (Iio t) t

theorem preservation [NeZero (Module.finrank ℝ E)]
    (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    (hr : Exhaustion S ρ K a b) (hcont : ContinuousTests h ρ a b)
    (t : ℝ) (ht : t ∈ Ioc a b) (x : M) (w v : TangentSpace I x) :
    0 ≤ (blocks S (clock a t) (h.kahler t) x).pair (J x) w v := by
  obtain ⟨c,hc,hc',hb⟩ := system_bounds h (a := a) (b := b) (ht.1.le.trans ht.2)
  let L := K + 27 * (Module.finrank ℝ E : ℝ) * c + 2*c + 1
  have hk := hr.hk
  have hl : 0 ≤ L := by unfold L; positivity
  have hl' : 27 * (Module.finrank ℝ E : ℝ) * c + 2*c < L-K := by unfold L; linarith
  apply (system h a).remove_weight ρ L a t x w v
  intro ε he
  have s : TestSystem.Slab E (system h a) ρ ε L a b c :=
    ⟨hc',he,hl,hr.lower,hr.compact,hb,hcont.charts ε L _,hcont.past ε L⟩
  refine s.nonneg ?_ t ht x w v
  intro r hrt y u z
  obtain ⟨φ,hφ⟩ := hr.support r hrt y
  exact excludes h hp s hc hk hl' hrt y u z hφ

end Harnack.Jets
end AncientKRF
