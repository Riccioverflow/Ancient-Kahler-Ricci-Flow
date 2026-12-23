import FullKRF.RealSlopes
import FullKRF.RealMass
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Lipschitz
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl

/-! # Fixed reference estimates for the limit potential
Adapted from H03-continue KRFShrinker.{LimitSlope,Reference}.
-/

/-! # Passing square-root and time estimates through H03 comparison maps -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set
open scoped NNReal

variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
  {r u K D : ℝ}

theorem window_nonneg (hl : WindowLimit c p σ ℓ)
    (hr : r ∈ Icc (1/2 : ℝ) 2) (x : (space c).M) : 0 ≤ ℓ r x := by
  apply ge_of_tendsto (window_pointwise c p hl hr x)
  exact Eventually.of_forall fun i =>
    terminal_nonneg B.control (mul_pos (B.pos _) (by linarith only [hr.1])) _ _

theorem limit_time_slope (hl : WindowLimit c p σ ℓ)
    (k : Propagation.Cap F K) (hc : TimeCorrection F D)
    (hr : r ∈ Icc (1/2 : ℝ) 2) (hu : u ∈ Icc (1/2 : ℝ) 2) (x : (space c).M) :
    |ℓ r x - ℓ u x| ≤ 16 * (ℓ r x + ℓ u x + D + K^2) * |r-u| := by
  have h1 := window_pointwise c p hl hr x
  have h2 := window_pointwise c p hl hu x
  apply le_of_tendsto_of_tendsto ((h1.sub h2).abs)
    ((((h1.add h2).add_const D).add_const (K^2)).const_mul 16 |>.mul_const |r-u|)
  exact Eventually.of_forall fun i =>
    length_time_slope B.control k hc (B.pos _) p (compare c (σ i) x) hr hu

omit [ConnectedSpace M] in
/-- The comparison time u can be chosen independently of the potential time r. -/
private theorem transfer_shift (hl : WindowLimit c p σ ℓ)
    (hr : r ∈ Icc (1/2 : ℝ) 2) (hu : 0 < u) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ T : ℝ, ∀ hT : 0 < T, ∀ x y : M,
      |Real.sqrt (redLength F.S 0 p x (T*r) + D) -
       Real.sqrt (redLength F.S 0 p y (T*r) + D)| ≤
        A * (riemannianEDistOf (Reduced.slice F 0 (mul_pos hT hu)) x y).toReal)
    (x y : (space c).M) :
    |Real.sqrt (ℓ r x + D) - Real.sqrt (ℓ r y + D)| ≤
      A * (Real.sqrt u⁻¹ * (riemannianEDistOf ((limit c).metric (-u)) x y).toReal) := by
  let X := ratioSeq c hu
  let P := ratioPoint c hu
  let Φ := ratioMaps c hu hl.1
  let : ConnectedSpace P.M := c.targetConn
  obtain ⟨C,hC⟩ := ratio_convergence c hu hl.1
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hC i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric _ i
  let f : ∀ i : ℕ, (X.obj i).M → ℝ :=
    fun i z => Real.sqrt (redLength F.S 0 p z (B.T (index c i)*r) + D)
  have hpoint (z : P.M) : Tendsto (fun i => f (σ i) (Φ.map i z))
      atTop (𝓝 (Real.sqrt (ℓ r z + D))) :=
    ((window_pointwise c p hl hr z).add_const D).sqrt
  have hbdd : ∃ b : ℝ, ∀ᶠ i in atTop, |f (σ i) (X.obj (σ i)).basepoint| ≤ b := by
    obtain ⟨b,hb'⟩ := (hpoint P.basepoint).abs.isBoundedUnder_le.eventually_le
    refine ⟨b,hb'.mono fun i hi => ?_⟩
    have he : Φ.map i P.basepoint = (X.obj (σ i)).basepoint := Φ.basepoint_map i
    rwa [he] at hi
  obtain ⟨ψ,g,hψ,hg,hconv⟩ :=
    Φ.exists_lipschitz_subseq_limit C href (ratio_complete c hu) f ⟨A,hA⟩
      (fun i z w => hb _ (B.pos _) z w) hbdd
  have heq (z : P.M) : g z = Real.sqrt (ℓ r z + D) :=
    tendsto_nhds_unique ((hconv {z} isCompact_singleton).tendsto_at (mem_singleton z))
      ((hpoint z).comp hψ.tendsto_atTop)
  have hh := hg (show P.M from x) (show P.M from y)
  rw [heq,heq] at hh
  change _ ≤ A * (riemannianEDistOf (scaleMetric u⁻¹ (inv_pos.mpr hu)
    ((limit c).metric (-u))) x y).toReal at hh
  rwa [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hh

theorem limit_sqrt_slice (hl : WindowLimit c p σ ℓ)
    (k : Propagation.Cap F K) (hc : TimeCorrection F D)
    (hr : r ∈ Icc (1/2 : ℝ) 2) (x y : (space c).M) :
    |Real.sqrt (ℓ r x + (D+K^2+1)) - Real.sqrt (ℓ r y + (D+K^2+1))| ≤
      6 * (riemannianEDistOf ((limit c).metric (-r)) x y).toReal := by
  have hr0 : 0 < r := by linarith only [hr.1]
  have hb := transfer_shift c p (D := D+K^2+1) hl hr hr0 (by norm_num : (0:ℝ) ≤ 3)
    (fun _ ht z w => sqrt_shift_space B.control k hc (mul_pos ht hr0) p z w) x y
  have hi : r⁻¹ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ hr0]; linarith only [hr.1]
  have hq : Real.sqrt r⁻¹ ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact hi⟩
  exact hb.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)

def reference (c : Seed B) := (limit c).metric (-(1/2 : ℝ))

theorem limit_sqrt_reference (hl : WindowLimit c p σ ℓ)
    (k : Propagation.Cap F K) (hc : TimeCorrection F D)
    (hr : r ∈ Icc (1/2 : ℝ) 2) (x y : (space c).M) :
    |Real.sqrt (ℓ r x + (D+K^2+1)) - Real.sqrt (ℓ r y + (D+K^2+1))| ≤
      (3 * windowFactor K * windowFactor K * Real.sqrt (1/2 : ℝ)⁻¹) *
        (riemannianEDistOf (reference c) x y).toReal := by
  have hr0 : 0 < r := by linarith only [hr.1]
  have hu : (0:ℝ) < 1/2 := by norm_num
  have hW := windowFactor_pos K
  unfold reference
  rw [mul_assoc (_ * _ * _)]
  apply transfer_shift c p hl hr hu (by positivity)
  intro T ht z w
  have he := window_distance B.control k le_rfl ht hr (mul_pos ht hr0) z w
  have ht' := mul_pos ht hu
  have hb := window_distance B.control k le_rfl ht'
    (r := 2) ⟨by norm_num,le_rfl⟩ (mul_pos ht' (by norm_num)) z w
  have hh : (riemannianEDistOf (Reduced.slice F 0 ht) z w).toReal ≤
      windowFactor K * (riemannianEDistOf (Reduced.slice F 0 ht') z w).toReal := by
    simpa only [show T * (1/2) * 2 = T by ring] using hb
  have h1 := sqrt_shift_space B.control k hc (mul_pos ht hr0) p z w
  apply h1.trans
  rw [mul_assoc (3 : ℝ),mul_assoc (3 : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hh hW.le)) (by norm_num)

end RealBackward
end AncientKRF
end

/-! # Monotonicity of the limit quadratic forms on the entire backward interval -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

variable (c : Seed B) {r u : ℝ}

private theorem inner_limit (hr : 0 < r) (x : (space c).M)
    (v : TangentSpace (𝓡 n) x) :
    Tendsto (fun i => ((B.term (index c i)).metric (-r+1)).inner (compare c i x)
      (mfderiv (𝓡 n) (𝓡 n) (compare c i) x v) (mfderiv (𝓡 n) (𝓡 n) (compare c i) x v))
      atTop (𝓝 (((limit c).metric (-r)).inner x v v)) := by
  have hi : StrictMono (id : ℕ → ℕ) := strictMono_id
  obtain ⟨C,hC⟩ := ratio_convergence c hr hi
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hC i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric _ i
  have h := C.tendsto_pullback_inner href x v v
  have hs := h.const_mul r
  simp only [ratio_metric c hr,ratioPoint,id_eq] at hs
  change Tendsto (fun i => r * (r⁻¹ * ((B.term (index c i)).metric (-r+1)).inner
      (compare c i x) (mfderiv (𝓡 n) (𝓡 n) (compare c i) x v)
      (mfderiv (𝓡 n) (𝓡 n) (compare c i) x v))) atTop
      (𝓝 (r * (r⁻¹ * ((limit c).metric (-r)).inner x v v))) at hs
  simp only [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at hs
  exact hs

theorem limit_inner_le (hr : 0 < r) (hru : r ≤ u)
    (x : (space c).M) (v : TangentSpace (𝓡 n) x) :
    ((limit c).metric (-r)).inner x v v ≤ ((limit c).metric (-u)).inner x v v := by
  apply le_of_tendsto_of_tendsto (inner_limit c hr x v) (inner_limit c (hr.trans_le hru) x v)
  filter_upwards [] with i
  have hT := B.pos (index c i)
  simp only [Train.term,F.dilate_metric,add_sub_cancel_right,scaleMetric_inner]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hT).le
  have hle := mul_le_mul_of_nonneg_left (neg_le_neg hru) hT.le
  have h0 := mul_nonpos_of_nonneg_of_nonpos hT.le (neg_nonpos.mpr hr.le)
  exact inner_mono B.control _ _ (hle.trans h0) h0 hle

theorem reference_le {r : ℝ} (hr : r ∈ Icc (1/2 : ℝ) 2)
    (x : (space c).M) (v : TangentSpace (𝓡 n) x) :
    (reference c).inner x v v ≤ ((limit c).metric (0-r)).inner x v v := by
  rw [zero_sub]
  exact limit_inner_le c (by norm_num) hr.1 x v

theorem reference_complete : RiemannianMetricComplete (reference c) :=
  (full c).complete _ (by norm_num)

end RealBackward
end AncientKRF
end
