import KRFRank.PairRange
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Excluding the initial boundary by the type-I estimate -/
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

namespace TwoPlanes
open Harnack.Local
open Harnack Harnack.Jets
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
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {x : M} {u v : TangentSpace I x}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

variable [SigmaCompactSpace M] {F : AncientFlow I M}


omit [BoundarylessManifold I M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem line_bound (hk : IsKahler g J) (x : M) (u v : TangentSpace I x) :
    |metricRm04 g x (vec4 u (J x u) v (J x v))| ≤
      rmNorm g x * (g.inner x u u * g.inner x v v) := by
  have he := abs_apply_le_sqrt_normSq_mul_prod g x 4 (metricRm04At g x)
    (vec4 u (J x u) v (J x v))
  rw [Fin.prod_univ_four] at he
  change _ ≤ rmNorm g x * (Real.sqrt (g.inner x u u) * Real.sqrt (g.inner x (J x u) (J x u)) *
    Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x (J x v) (J x v))) at he
  have hn (w : TangentSpace I x) : 0 ≤ g.inner x w w := by
    by_cases hz : w = 0
    · simp [hz]
    exact (g.pos _ w hz).le
  rw [hk.orthogonal,hk.orthogonal,mul_assoc _ (Real.sqrt (g.inner x v v)),
    Real.mul_self_sqrt (hn u),Real.mul_self_sqrt (hn v)] at he
  exact he

omit [BoundarylessManifold I M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem test_bound (hk : IsKahler g J) (hw : weight g x u v = 1) :
    onPair J x u v (metricRm04 g x) ≤ rmNorm g x := by
  have ha := (abs_le.mp (line_bound hk x u u)).2
  have hb := (abs_le.mp (line_bound hk x v v)).2
  have hc := (abs_le.mp (line_bound hk x u v)).1
  unfold onPair
  refine le_trans (b := rmNorm g x * (weight g x u v)^2) ?_ (by rw [hw,one_pow,mul_one])
  unfold weight
  linarith only [ha,hb,hc]

omit [BoundarylessManifold I M] in
theorem remote_max [CompactSpace M] (hk : F.Kahler J) (hi : F.IsTypeI)
    {b c : ℝ} (ht : b < 0) (hc : c ∈ pairValues (F.S.metric b) J x) (hc' : 0 < c) :
    ∃ a t : ℝ, a < t ∧ t < 0 ∧ ∃ p : M, ∃ d > (0:ℝ), ∃ y w,
      weight (F.S.metric t) p y w = 1 ∧ onPair J p y w (metricRm04 (F.S.metric t) p) = d ∧
      ∀ s ∈ Icc a t, ∀ z : M, ∀ v u,
        onPair J z v u (metricRm04 (F.S.metric s) z) ≤ d * weight (F.S.metric s) z v u ^ 2 := by
  obtain ⟨C,hC,h⟩ := hi
  let a := b-C/c
  have ha : a ≤ b := sub_le_self _ (div_pos hC hc').le
  have hu : C / (1 + |a|) < c := by
    rw [div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ hc']
    unfold a
    linarith only [neg_le_abs (b-C/c),ht]
  obtain ⟨t,⟨hl,hr⟩,p,d,hd,y,w,hw,hm,hb⟩ := pair_max hk ha ht.le hc
  have hl' : a < t := by
    refine lt_of_le_of_ne hl ?_
    intro he
    have h₁ := test_bound (hk t (hr.trans ht.le)) hw
    rw [hm] at h₁
    rw [he] at hu
    exact (hu.not_ge ((hd.trans h₁).trans (h _ (hr.trans ht.le) p)))
  exact ⟨a,t,hl',hr.trans_lt ht,p,d,hc'.trans_le hd,y,w,hw,hm,
    fun s hs => hb s ⟨hs.1,hs.2.trans hr⟩⟩

end TwoPlanes
end AncientKRF
end
