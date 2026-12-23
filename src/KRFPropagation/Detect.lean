import KRFPropagation.Local

/-! # Detecting scalar curvature at large backward scales -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.SolutionBasic
namespace AncientKRF.Propagation
open AncientKRF.Harnack.Height

set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {J : TangentJ I M} {x : M} {κ K b T L B : ℝ}

/-- The three threshold conditions are at the later, fixed time. -/
theorem scales {d R : ℝ} (hr : 0 < R) (hl : 1 ≤ L)
    (h1 : 1 ≤ T) (hd : d^2 ≤ T) (hR : 1/R ≤ T)
    (eB : B = L*clock (-T)) :
    d ≤ B ∧ 1 ≤ R*B^2 ∧ 4*B < (8*L+1)*Real.sqrt T ∧ (2*B)^2 ≤ 8*L^2*T := by
  have ht : 0 < T := zero_lt_one.trans_le h1
  have hL : 0 < L := zero_lt_one.trans_le hl
  have c := clock_pos (neg_nonpos.mpr ht.le)
  have hsq := clock_sq (neg_nonpos.mpr ht.le)
  have s := Real.sqrt_pos.mpr ht
  have ss := Real.sq_sqrt ht.le
  have bl : clock (-T) ≤ B := by
    rw [eB]
    exact le_mul_of_one_le_left c.le hl
  have bp : 0 < B := c.trans_le bl
  have ht' : T ≤ B^2 := by
    have hu : (clock (-T))^2 ≤ B^2 := pow_le_pow_left₀ c.le bl 2
    linarith only [hsq,hu]
  have db : d ≤ B := by
    by_contra! hbad
    have hmul := mul_pos (sub_pos.mpr hbad) (add_pos (bp.trans hbad) bp)
    linarith only [hd,ht',hmul]
  have ub : clock (-T) ≤ 2 * Real.sqrt T := by
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad) (add_pos c (mul_pos (by norm_num : (0:ℝ) < 2) s))
    linarith only [hp,ss,h1,hsq]
  refine ⟨db,(div_le_iff₀' hr).mp (hR.trans ht'),?_,?_⟩
  · linarith only [s,eB,mul_le_mul_of_nonneg_left ub hL.le]
  · rw [eB,mul_pow,mul_pow,hsq]
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg L)]

variable [SigmaCompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] {F : AncientFlow I M}
local notation "P" => penalty (Module.finrank ℝ E) K

/-- Curvature at one later point forces a lower bound on a ball at time −T.
The radius factor and scalar lower bound do not depend on the mark. -/
theorem detect (h : F.KappaSolution J κ) (k : Cap F K) (hk : 0 < K)
    (hb : b < 0) (hr : 0 < F.S.scalar b x)
    (he : L = speed P K 2) (o : M) (h1 : 1 ≤ T) (ht : -b ≤ T)
    (hd : (radius F.S o b x)^2 ≤ T) (hR : 1/F.S.scalar b x ≤ T) :
    ∃ y, radius F.S o (-T) y < (8*L+1)*Real.sqrt T ∧
        1/(8*L^2) ≤ T*F.S.scalar (-T) y := by
  have hl : 1 ≤ L := he ▸ speed_ge (penalty_nn _ _) hk.le (by norm_num)
  let B := L * clock (-T)
  obtain ⟨hu,hv,hw,hz⟩ := scales hr hl h1 hd hR (show B = L*clock (-T) from rfl)
  obtain ⟨y,hy,hq⟩ := local_lower h k hk o hb (by linarith : -T ≤ b) he
    (show B = L*clock (-T) from rfl) hu hv
  have hL : 0 < L := zero_lt_one.trans_le hl
  refine ⟨y,hy.trans_lt hw,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have hn := (h.curvature (by linarith : -T ≤ 0) y).1
  linarith only [hq,mul_le_mul_of_nonneg_left hz hn]

/-- The marks may range through an expanding ball in the later metric. -/
theorem visible (h : F.KappaSolution J κ) (hi : F.IsTypeI)
    {a : ℝ} (ha : a ≤ 0) {z : M} (hz : metricRm04At (F.S.metric a) z ≠ 0) :
    ∃ b < 0, ∃ x : M, ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
    ∀ o : M, (radius F.S o b x)^2 ≤ T →
      ∃ y, radius F.S o (-T) y < A*Real.sqrt T ∧ δ ≤ T*F.S.scalar (-T) y := by
  obtain ⟨c,hc,hg⟩ := h.scalar_lower ha hz
  obtain ⟨x,hx⟩ := hg (a-1) (by linarith)
  have hr : 0 < F.S.scalar (a-1) x := lt_trans (by positivity) hx
  obtain ⟨K,hk,k⟩ := cap_of_decay hi
  let L := speed (penalty (Module.finrank ℝ E) K) K 2
  have hl : 1 ≤ L := speed_ge (penalty_nn _ _) hk.le (by norm_num)
  have hL : 0 < L := zero_lt_one.trans_le hl
  refine ⟨a-1,by linarith,x,8*L+1,by positivity,1/(8*L^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (-(a-1)),
    eventually_ge_atTop (1/F.S.scalar (a-1) x)] with T h1 ht hR
  intro o hd
  exact detect h k hk (by linarith : a-1 < 0) hr (show L = _ from rfl) o h1 ht hd hR

end AncientKRF.Propagation
