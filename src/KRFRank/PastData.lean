import KRFPast.Inclusive
import KRFHeight.Exhaust
import KRFExperiment.TraceBound
import KRFRank.EarlierFlow

/-! # A negatively terminated ancient flow for the paired Harnack estimates -/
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

namespace Harnack.Past
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)
variable [SigmaCompactSpace M]

/-- The constant extension beyond the right endpoint is used only for spatial
coefficient bounds. Evolution equations hold on the closed past. -/
structure DataOnPast (S : SolutionFamily (I := I) (M := M)) (J : TangentJ I M) : Prop where
  complete : ∀ t, RiemannianMetricComplete (S.metric t)
  solution : IsSolutionOn S (RealTimeInterval.infiniteClosed 0 0 le_rfl)
  stopped : ∀ t, S.metric (min t 0) = S.metric t
  kahler : ∀ t, IsKahler (S.metric t) J
  bk : ∀ t x, BKAt (S.metric t) J x
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, rmNorm (S.metric t) x ≤ C
  shi : ∀ a ≤ (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ a, ∀ x, Coeff (S.metric t) x B

variable {F : AncientFlow I M}

def stopAt (F : AncientFlow I M) {b : ℝ} (hb : b < 0) : AncientFlow I M where
  S := ⟨fun t => F.S.metric (b + min t 0)⟩
  complete := fun t _ => F.complete _ (add_nonpos hb.le (min_le_right t 0))
  smooth := by
    apply (F.endingAt hb.le).smooth.congr
    rintro ⟨t,x⟩ ht
    dsimp only
    rw [min_eq_left (show t ≤ 0 from ht.1)]
    rfl
  equation := by
    intro t ht x u v
    change HasDerivWithinAt (fun s => (F.S.metric (b + min s 0)).inner x u v)
      (-2 * metricRicciAt (F.S.metric (b + min t 0)) x (vec2 u v)) _ _
    rw [min_eq_left ht]
    refine ((F.endingAt hb.le).equation t ht x u v).congr ?_ ?_
    · intro s hs
      rw [min_eq_left (show s ≤ 0 from hs)]
      rfl
    rw [min_eq_left ht]
    rfl

variable [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem spatial_control (h : F.UniformCurvature) {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ x, Coeff (F.S.metric t) x B := by
  obtain ⟨K,_,hr⟩ := h
  have hK (t : ℝ) (ht : t ∈ Icc (a-1) b) (x : M) :
      normSq0S (F.S.metric t) x 4 (F.S.rm04 t x) ≤ K^2 := by
    have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr t (ht.2.trans hb.le) x) 2
    rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at q
    exact q
  obtain ⟨B,hB,ch⟩ := hamilton_unshifted_coefficients_bound_on_slab F.S F.onPast
    (sub_lt_self a one_pos) hab (fun _ ht => ht.2.trans hb.le) (fun _ ht => ht.2.trans_lt hb)
    (F.complete _ (by linarith)) (sq_nonneg K) hK
  refine ⟨B,hB,fun t ht x => ⟨fun e he => ?_⟩⟩
  have c := ch t ht x e he
  simp only [pForm_eval,mBar_eval,hamiltonPAt_apply]
  exact c

omit [BoundarylessManifold I M] in
theorem data (hk : F.Kahler J) (hn : F.HasBK J) (hc : F.UniformCurvature)
    {b : ℝ} (hb : b < 0) : DataOnPast (stopAt F hb).S J := by
  have hl (t : ℝ) : b + min t 0 ≤ 0 := add_nonpos hb.le (min_le_right _ _)
  refine ⟨fun t => F.complete _ (hl t),(stopAt F hb).onPast,?_,
    fun t => hk _ (hl t),fun t => hn _ (hl t),?_,?_⟩
  · intro t
    change F.S.metric (b + min (min t 0) 0) = F.S.metric (b + min t 0)
    rw [min_eq_left (min_le_right t 0)]
  · obtain ⟨C,hC,h⟩ := hc
    exact ⟨C,hC,fun t => h _ (hl t)⟩
  intro a ha
  obtain ⟨B,hB,h⟩ := spatial_control hc (a := b+a) (by linarith) hb
  refine ⟨B,hB,fun t ht => h (b + min t 0) ?_⟩
  exact ⟨add_le_add le_rfl (le_min ht ha),add_le_of_nonpos_right (min_le_right _ _)⟩

end Harnack.Past
end AncientKRF
end
