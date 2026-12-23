import KRFInfinity.Distance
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
def Nondecay (S : SolutionFamily (I := I) (M := M)) (p : M) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r →
    ∃ x, ENNReal.ofReal r < riemannianEDistOf (S.metric 0) p x ∧ ε < S.scalar 0 x

def values (S : SolutionFamily (I := I) (M := M)) (p : M) (a : ℝ) : Set ℝ :=
  {r | ∃ t : ℝ, a ≤ t ∧ ∃ x, a ≤ radius S p t x ∧ S.scalar t x = r}

def cap (S : SolutionFamily (I := I) (M := M)) (p : M) (a : ℝ) :=
  sSup (values S p a)

def level (S : SolutionFamily (I := I) (M := M)) (p : M) :=
  sInf (range (cap S p))

theorem thick (d : Steady.Reduction S h p) (peak : ScalarPeak S p) (z : Nondecay S p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ∃ r ∈ values S p a, ε < r := by
  obtain ⟨ε,he,Z⟩ := z
  refine ⟨ε,he,fun a => ?_⟩
  let t := max a 1
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨x,hx,hs⟩ := Z (Real.exp |0-t| * t) (by positivity)
  have hnew := hs.trans_le (Strong.monotone_scalar h d.toEquality.toSharp x ht.le)
  refine ⟨_,⟨t,le_max_left _ _,x,?_,rfl⟩,hnew⟩
  have hu : Real.exp |0-t| * t < radius S p 0 x := by
    have j := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (riemannianEDistOf_ne_top _ _ _)).mpr hx
    rwa [ENNReal.toReal_ofReal (by positivity)] at j
  exact (le_max_left a 1).trans
    (le_of_mul_le_mul_left (hu.le.trans (radius_compare h peak p x 0 t)) (Real.exp_pos _))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] in
theorem above (peak : ScalarPeak S p) (a : ℝ) : BddAbove (values S p a) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t,_,x,_,rfl⟩
  exact (peak.bounds t x).2

theorem levels (d : Steady.Reduction S h p) (peak : ScalarPeak S p) (z : Nondecay S p) :
    0 < level S p ∧ level S p ≤ 1 ∧
    ∀ a, (values S p a).Nonempty ∧ level S p ≤ cap S p a := by
  obtain ⟨ε,he,lo⟩ := thick d peak z
  have b : ε ∈ lowerBounds (range (cap S p)) := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨r,hr,h⟩ := lo a
    exact h.le.trans (le_csSup (above peak a) hr)
  have hx (a : ℝ) := csInf_le (show BddBelow (range (cap S p)) from ⟨_,b⟩)
    (mem_range_self a)
  have ne (a : ℝ) : (values S p a).Nonempty := by
    obtain ⟨r,hr,_⟩ := lo a
    exact ⟨r,hr⟩
  refine ⟨he.trans_le (le_csInf (range_nonempty _) b), (hx 0).trans ?_,
    fun a => ⟨ne a,hx a⟩⟩
  apply csSup_le (ne 0)
  rintro _ ⟨t,_,x,_,rfl⟩
  exact (peak.bounds t x).2

end Infinity
end AncientKRF
