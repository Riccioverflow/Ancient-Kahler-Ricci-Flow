import KRFInfinity.Tail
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


namespace Infinity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter Harnack Harnack.Height
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} [SigmaCompactSpace M] [ConnectedSpace M]
  {h : EternalKappaSolution S J κ}
/-- Tail maxima use both large times and large distances in the corresponding slice. -/
structure Selection (S : SolutionFamily (I := I) (M := M)) (p : M) where
  time : ℕ → ℝ
  center : ℕ → M
  late : ∀ i : ℕ, (i:ℝ) ≤ time i
  far : ∀ i : ℕ, (i:ℝ) ≤ radius S p (time i) (center i)
  pos : 0 < level S p
  top : level S p ≤ 1
  peak : Tendsto (fun i => S.scalar (time i) (center i)) atTop (𝓝 (level S p))

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem tail_upper (peak : ScalarPeak S p) {b : ℝ} (hb : level S p < b) :
    ∃ a, ∀ t, a ≤ t → ∀ x, a ≤ radius S p t x → S.scalar t x < b := by
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_lt_of_csInf_lt (range_nonempty (cap S p)) hb
  exact ⟨a,fun t ht x hx =>
    lt_of_le_of_lt (le_csSup (above peak a) ⟨t,ht,x,hx,rfl⟩) ha⟩

theorem select (d : Steady.Reduction S h p) (peak : ScalarPeak S p) (z : Nondecay S p) :
    Nonempty (Selection S p) := by
  obtain ⟨hl,hu,hv⟩ := levels d peak z
  have pick (i : ℕ) : ∃ t : ℝ, (i:ℝ) ≤ t ∧ ∃ x,
      (i:ℝ) ≤ radius S p t x ∧ level S p - tolerance i < S.scalar t x := by
    obtain ⟨_,⟨t,ht,x,hx,rfl⟩,hr⟩ := exists_lt_of_lt_csSup (hv i).1
      ((sub_lt_self _ (tolerance_pos i)).trans_le (hv i).2)
    exact ⟨t,ht,x,hx,hr⟩
  choose t ht x hx hr using pick
  refine ⟨t,x,ht,hx,hl,hu,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    have H : Tendsto (fun i => level S p - tolerance i) atTop (𝓝 (level S p)) := by
      simpa using tolerance_zero.const_sub (level S p)
    filter_upwards [H.eventually (Ioi_mem_nhds hb)] with i hi using hi.trans (hr i)
  · intro b hb
    obtain ⟨a,ha⟩ := tail_upper peak hb
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)]
      with i hi using ha _ (hi.trans (ht i)) _ (hi.trans (hx i))

end Infinity
end AncientKRF
