import KRFRank.BarrierHigh

/-! # Continuous barrier with upper supports on the entire space -/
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

namespace ParabolicComparison
open Harnack hiding clock
open Harnack.Height Harnack.Jets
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
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

open Propagation

variable {K D P ε : ℝ} {m : ℕ}

variable [SigmaCompactSpace M] [ConnectedSpace M] {F : AncientFlow I M} {o : M}

omit [BoundarylessManifold I M] in
theorem ratio_cont (F : AncientFlow I M) (o x : M) (hd : 0 < D) (ht : t < 0) :
    ContinuousAt (fun p : ℝ × M => ratio D (radius F.S o) p.1 p.2) (t,x) := by
  have hc : ContinuousAt (fun p : ℝ × M => clock p.1) (t,x) :=
    (clock_cont.comp continuous_fst).continuousAt
  exact ((continuousAt_const.mul hc).inv₀ (mul_pos hd (clock_pos ht.le)).ne').mul
    (radius_cont F o x ht)

omit [BoundarylessManifold I M] in
theorem barrier_cont (F : AncientFlow I M) (o x : M) (hd : 0 < D) (ht : t < 0) (m : ℕ) :
    ContinuousAt (fun p : ℝ × M => barrier m D (radius F.S o) p.1 p.2) (t,x) := by
  have hc : ContinuousAt (fun p : ℝ × M => clock p.1) (t,x) :=
    (clock_cont.comp continuous_fst).continuousAt
  exact ((hc.pow 3).inv₀ (pow_ne_zero 3 (clock_pos ht.le).ne')).mul
    ((profile_cont.continuousAt.comp (ratio_cont F o x hd ht)).pow _)

variable [NeZero (Module.finrank ℝ E)]

theorem upper (h : F.KappaSolution J κ) (k : Cap F K)
    (p : Parameters K (penalty (Module.finrank ℝ E) K) m D ε) (o : M) (ht : t < 0) (x : M) :
    ∃ f v, Upper F.S m D ε (radius F.S o) t x f v := by
  have hd := p.positive
  have hc := clock_pos ht.le
  rcases le_or_gt 1 (ratio D (radius F.S o) t x) with hu|hu
  · rw [ratio,inv_mul_eq_div,le_div_iff₀ (mul_pos hd hc),one_mul] at hu
    obtain ⟨φ,r⟩ := distance h k o ht ((le_mul_of_one_le_left hc.le p.large).trans hu)
    exact high_upper p ht (by rwa [ratio,inv_mul_eq_div,le_div_iff₀ (mul_pos hd hc),one_mul]) r
  have hr := ratio_cont F o x hd ht
  have hs : ContinuousAt (fun y => ratio D (radius F.S o) t y) x :=
    hr.comp (f := fun y => (t,y)) (continuous_const.prodMk continuous_id).continuousAt
  have ht' : ContinuousAt (fun s => ratio D (radius F.S o) s x) t :=
    hr.comp (f := fun s => (s,x)) (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨_,0,?_,?_,?_,constant F.S x t 1,?_⟩
  · rw [flat hu.le,one_pow]
  · filter_upwards [hs.eventually (gt_mem_nhds hu)] with y hy
    rw [flat hy.le,one_pow]
  · filter_upwards [ht'.continuousWithinAt.eventually (gt_mem_nhds hu)] with s hs'
    rw [flat hs'.le,one_pow]
  · have he := p.pos
    simp only [rate,ite_eq_right (show ¬2 ≤ ratio D (radius F.S o) t x by linarith),mul_zero,
      zero_sub,mul_one,neg_nonpos]
    positivity

end ParabolicComparison
end AncientKRF
end
