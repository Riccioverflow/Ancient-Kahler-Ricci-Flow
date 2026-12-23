import KRFPropagation.Gap
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.LocalDistanceComparison

/-! # Moving the reference metric to the terminal time -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Harnack.Height
variable [ConnectedSpace M]

omit [BoundarylessManifold I M] in
theorem compare_terminal (hb : b ≤ 0) (hc : F.UniformCurvature) :
    ∃ m > (0:ℝ), ∀ p q : M, radius F.S p b q ≤ m * radius F.S p 0 q := by
  obtain ⟨N,_,hN⟩ := hc
  let m := Real.exp ((Module.finrank ℝ E : ℝ)^2 * Real.sqrt (N^2) * |b-0|)
  have hm : 0 < m := Real.exp_pos _
  have hr (t : ℝ) (ht : t ∈ Icc b 0) (x : M) :
      normSq0S (F.S.metric t) x 4 (F.S.rm04 t x) ≤ N^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hN t ht.2 x) 2
    rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at h
    exact h
  refine ⟨m,hm,fun p q => ?_⟩
  have he : riemannianEDistOf (F.S.metric b) p q ≤
      ENNReal.ofReal m * riemannianEDistOf (F.S.metric 0) p q :=
    (riemannianEDistOf_exp_bounds_of_curvature_bound F.S F.onPast
      (a := b) (b := 0) (fun _ h => h.2) (fun _ h => h.2) hr
      ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ p q).2
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (riemannianEDistOf_ne_top _ _ _)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hm.le] at ht
  exact ht

variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]
open Propagation

/-- Increase the allowed Type I constant to accommodate the comparison
of the two fixed metrics, without moving the positive point. -/
theorem terminal_visible (h : F.KappaSolution J κ) (hi : F.IsTypeI)
    {a : ℝ} (ha : a ≤ 0) {z : M} (hz : metricRm04At (F.S.metric a) z ≠ 0) :
    ∃ q : M, ∀ R : ℝ, 0 ≤ R → ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
    ∀ p : M, radius F.S p 0 q ≤ R*Real.sqrt T →
      ∃ y, radius F.S p (-T) y < A*Real.sqrt T ∧ δ ≤ T*F.S.scalar (-T) y := by
  obtain ⟨c,hc,hg⟩ := h.scalar_lower ha hz
  let b := a-1
  have hb : b < 0 := sub_neg.mpr (ha.trans_lt zero_lt_one)
  obtain ⟨q,hq⟩ := hg b (by unfold b; linarith)
  have hr : 0 < F.S.scalar b q := lt_trans (by positivity) hq
  obtain ⟨m,hm,hdist⟩ := compare_terminal hb.le h.bounded
  obtain ⟨K,hk,k⟩ := cap_of_decay hi
  refine ⟨q,fun R hR => ?_⟩
  let H' := K+m*R
  have hp : 0 < H' := by unfold H'; positivity
  have hk' : Cap F H' := by
    intro r hrs y
    apply (k r hrs y).trans
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hk.le (le_add_of_nonneg_right (mul_nonneg hm.le hR)) 2) (sq_nonneg _)
  let P := penalty (Module.finrank ℝ E) H'
  have hP : 0 ≤ P := penalty_nn _ _
  let L := speed P H' 2
  have hl : 1 ≤ L := speed_ge hP hp.le (by norm_num)
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hmR : m*R ≤ L := by
    have hg' : m*R ≤ H' := le_add_of_nonneg_left hk.le
    unfold L speed
    linarith only [hP,hp,hg']
  refine ⟨8*L+1,by positivity,1/(8*L^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (-b),
    eventually_ge_atTop (1/F.S.scalar b q)] with T h1 ht hT
  intro p hq'
  have ht0 : 0 < T := zero_lt_one.trans_le h1
  let B := L * clock (-T)
  have hqB : radius F.S p b q ≤ B := by
    calc
      _ ≤ m*radius F.S p 0 q := hdist p q
      _ ≤ m*(R*Real.sqrt T) := mul_le_mul_of_nonneg_left hq' hm.le
      _ = (m*R)*Real.sqrt T := (mul_assoc _ _ _).symm
      _ ≤ L*Real.sqrt T := mul_le_mul_of_nonneg_right hmR (Real.sqrt_nonneg _)
      _ ≤ B := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : T ≤ 1 - (-T))) hL.le
  obtain ⟨_,hv,hw,hz'⟩ := scales hr hl h1 (show (0:ℝ)^2 ≤ T by linarith)
    hT (show B = L*clock (-T) from rfl)
  obtain ⟨y,hy,hu⟩ := local_lower h hk' hp p hb (by linarith : -T ≤ b)
    (show L = speed P H' 2 from rfl) (show B = L*clock (-T) from rfl) hqB hv
  refine ⟨y,hy.trans_lt hw,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have hn := (h.curvature (neg_nonpos.mpr ht0.le) y).1
  linarith only [hu,mul_le_mul_of_nonneg_left hz' hn]

end AncientKRF.Reduced
