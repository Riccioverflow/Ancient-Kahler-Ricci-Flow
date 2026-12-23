import KRFSelection.Slow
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

/-- A sequence of actual points and times with small scalar time derivative. -/
theorem slow_select (d : Steady.Reduction S h p) (peak : ScalarPeak S p) (z : Nondecay S p) :
    ∃ B : Selection S p, ∀ i,
      deriv (fun s => S.scalar s (B.center i)) (B.time i) < 2 * tolerance i := by
  obtain ⟨hl,hu,_⟩ := levels d peak z
  choose t ht x hx hr hj using fun i : ℕ => slow_point d peak z (tolerance_pos i) i
  refine ⟨⟨t,x,ht,hx,hl,hu,tendsto_order.mpr ⟨?_,?_⟩⟩,hj⟩
  · intro b hb
    have H : Tendsto (fun i => level S p - tolerance i) atTop (𝓝 (level S p)) := by
      simpa using tolerance_zero.const_sub (level S p)
    filter_upwards [H.eventually (Ioi_mem_nhds hb)] with i hi using hi.trans (hr i)
  · intro b hb
    obtain ⟨a,ha⟩ := tail_upper peak hb
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)]
      with i hi using ha _ (hi.trans (ht i)) _ (hi.trans (hx i))

/-- This property is needed for the strict reduction only. -/
def Slow (B : Train J κ) : Prop :=
  ∀ i, deriv (fun s => B.S.scalar s (B.center i)) (B.time i) < 2 * tolerance (B.σ i)

theorem train (d : Steady.Reduction S h p) (peak : ScalarPeak S p) (z : Nondecay S p) :
    ∃ B : Train J κ, Steady.Reduction B.S B.h B.p ∧ Slow B := by
  obtain ⟨b,hb⟩ := slow_select d peak z
  exact ⟨⟨S,p,h,peak,b,id,strictMono_id⟩,d,hb⟩

end Infinity
end AncientKRF
