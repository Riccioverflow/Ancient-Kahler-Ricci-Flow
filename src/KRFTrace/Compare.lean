import KRFTrace.Lower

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

namespace Harnack.Rigidity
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
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

open Data
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t d : ℝ} {x : M} {G Z : ℝ → M → ι → ι → ℝ}

/- A lower test can be compared on just two slices through a contact.
Off the center it suffices to compare its Gram-corrected value. -/
omit [T2Space M] [CompleteSpace E] in
theorem GramJet.lower (h : GramJet S t x G d) {R : ι → ι → ℝ}
    (k : ∀ i j, ScalarJet S t x (fun r y => Z r y i j) (R i j))
    (hn : 0 ≤ ∑ i, R i i) {f : ℝ → M → ℝ} {m : ℝ} (hf : ScalarJet S t x f m)
    (h0 : f t x = ∑ i, Z t x i i)
    (hs : ∀ᶠ y in 𝓝 x, 0 < correction (G t y) →
      correction (G t y) * f t y ≤ polynomial (G t y) (Z t y))
    (hp : ∀ᶠ r in 𝓝[<] t, 0 < correction (G r x) →
      correction (G r x) * f r x ≤ polynomial (G r x) (Z r x)) :
    -(d * f t x) ≤ m := by
  obtain ⟨hc,hz,eq⟩ := h.adjust
  have p := minus (h.poly k) (hf.mul hc hz)
  have u : polynomial (G t x) (Z t x) - f t x * correction (G t x) = 0 := by
    rw [eq,mul_one,h0,show G t x = _ from funext fun i => funext (h.normal i),
      polynomial_id,sub_self]
  have z := p.minimum u
  have pos : 0 < correction (G t x) := by rw [eq]; norm_num
  have r := hc.reg.first.self_of_nhds.continuousAt.eventually (Ioi_mem_nhds pos)
  have s := hc.eqn.1.continuousAt.eventually (Ioi_mem_nhds pos)
  have le := z (by
    filter_upwards [hs,r] with y j h'
    rw [mul_comm]
    exact sub_nonneg.mpr (j h')) (by
    filter_upwards [hp,s.filter_mono nhdsWithin_le_nhds] with y j h'
    rw [mul_comm]
    exact sub_nonneg.mpr (j h'))
  rw [eq,mul_one,mul_zero,add_zero,← h0] at le
  linarith


end Harnack.Rigidity
end AncientKRF
