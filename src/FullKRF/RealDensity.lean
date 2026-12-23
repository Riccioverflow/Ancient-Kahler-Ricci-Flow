import FullKRF.RealReference
import FullKRF.RealWeak
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Lipschitz
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.GradientIdentities
import DifferentialGeometry.Analysis.Integration.Integral.CutoffProfile
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability

/-! # Spatial regularity and total density of the limit
Adapted from H03-continue KRFShrinker.{DensityLip,Gradient,Product}.
-/

/-! # Local space-time Lipschitz regularity of the limit density -/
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
local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀

variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ} {K D : ℝ}

def rootConstant (K : ℝ) : ℝ :=
  3 * windowFactor K * windowFactor K * Real.sqrt (1/2 : ℝ)⁻¹

theorem rootConstant_nonneg (K : ℝ) : 0 ≤ rootConstant K := by
  have hK := windowFactor_pos K
  unfold rootConstant
  positivity

/-- The constant is uniform on the entire time interval. -/
theorem shifted_growth (hl : WindowLimit c p σ ℓ)
    (k : Propagation.Cap F K) (hc : TimeCorrection F D) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ r ∈ Icc (1/2 : ℝ) 2, ∀ x : (space c).M,
      Real.sqrt (ℓ r x + (D+K^2+1)) ≤
        H * (1 + (riemannianEDistOf (reference c) (space c).basepoint x).toReal) := by
  let o := (space c).basepoint
  have ho : ContinuousOn (fun r => ℓ r o) (Icc (1/2 : ℝ) 2) :=
    hl.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr,mem_univ o⟩)
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image (ho.add continuousOn_const :
    ContinuousOn (fun r => ℓ r o + (D+K^2+1)) (Icc (1/2 : ℝ) 2))
  have hC := rootConstant_nonneg K
  refine ⟨Real.sqrt A + rootConstant K, by positivity, fun r hr x => ?_⟩
  have hB := Real.sqrt_le_sqrt (show ℓ r o + (D+K^2+1) ≤ A from hA ⟨r,hr,rfl⟩)
  have hd : 0 ≤ (riemannianEDistOf (reference c) o x).toReal := ENNReal.toReal_nonneg
  have h1 : |Real.sqrt (ℓ r o + (D+K^2+1)) - Real.sqrt (ℓ r x + (D+K^2+1))| ≤
      rootConstant K * (riemannianEDistOf (reference c) o x).toReal :=
    limit_sqrt_reference c p hl k hc hr o x
  linarith only [hB,(abs_le.mp h1).1,hC,mul_nonneg (Real.sqrt_nonneg A) hd]

private theorem root_diff {X Y Q d C A : ℝ} (hx : 0 ≤ X+Q) (hy : 0 ≤ Y+Q)
    (hx' : Real.sqrt (X+Q) ≤ A) (hy' : Real.sqrt (Y+Q) ≤ A)
    (hC : 0 ≤ C) (hd : 0 ≤ d)
    (h : |Real.sqrt (X+Q) - Real.sqrt (Y+Q)| ≤ C*d) :
    |X-Y| ≤ 2*A*C*d := by
  calc
    |X-Y| = |(Real.sqrt (X+Q) - Real.sqrt (Y+Q)) *
        (Real.sqrt (X+Q) + Real.sqrt (Y+Q))| := by
      rw [mul_comm (_ - _) (_ + _),← sq_sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
      ring_nf
    _ ≤ C*d*(2*A) := by
      rw [abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact mul_le_mul h (by linarith) (by positivity) (mul_nonneg hC hd)
    _ = _ := by ring

theorem joint_slope (hl : WindowLimit c p σ ℓ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ x ∈ riemannianClosedBallOf (reference c) (space c).basepoint R,
      ∀ y ∈ riemannianClosedBallOf (reference c) (space c).basepoint R,
      ∀ r u : Icc (1/2 : ℝ) 2, |ℓ r x - ℓ u y| ≤
        (C : ℝ) * ((riemannianEDistOf (reference c) x y).toReal + |(r : ℝ) - u|) := by
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay B.decay
  obtain ⟨D,hc⟩ := time_correction B.control B.decay
  obtain ⟨H,hH,hb⟩ := shifted_growth c p hl k hc
  let A := H * (1+R)
  have hA : 0 ≤ A := by unfold A; positivity
  have hD := hc.1
  have hC := rootConstant_nonneg K
  let S := 2*A*rootConstant K
  let U := 32*A^2
  have hs : 0 ≤ S := by unfold S; positivity
  have hu : 0 ≤ U := by unfold U; positivity
  have hball (z : (space c).M) (hz : z ∈ riemannianClosedBallOf (reference c) (space c).basepoint R)
      (v : Icc (1/2 : ℝ) 2) : Real.sqrt (ℓ v z + (D+K^2+1)) ≤ A := by
    have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (show riemannianEDistOf (reference c) (space c).basepoint z ≤ ENNReal.ofReal R from hz)
    rw [ENNReal.toReal_ofReal hR] at hd
    exact (hb v v.property z).trans (mul_le_mul_of_nonneg_left (by linarith) hH)
  have hn (z : (space c).M) (v : Icc (1/2 : ℝ) 2) : 0 ≤ ℓ v z + (D+K^2+1) :=
    add_nonneg (window_nonneg c p hl v.property z) (by positivity)
  refine ⟨⟨S+U,add_nonneg hs hu⟩,fun x hx y hy r u => ?_⟩
  have hspace : |ℓ r x - ℓ r y| ≤ S*(riemannianEDistOf (reference c) x y).toReal :=
    root_diff (hn x r) (hn y r) (hball x hx r) (hball y hy r) hC ENNReal.toReal_nonneg
      (limit_sqrt_reference c p hl k hc r.property x y)
  have htime : |ℓ r y - ℓ u y| ≤ U * |(r : ℝ) - u| := by
    apply (limit_time_slope c p hl k hc r.property u.property y).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold U
    linarith only [(Real.sqrt_le_iff.mp (hball y hy r)).2,
      (Real.sqrt_le_iff.mp (hball y hy u)).2,hD,sq_nonneg K]
  change _ ≤ (S+U) * _
  linarith only [abs_sub_le (ℓ r x) (ℓ r y) (ℓ u y),hspace,htime,
    mul_nonneg hs (abs_nonneg ((r : ℝ) - u)),
    mul_nonneg hu (show 0 ≤ (riemannianEDistOf (reference c) x y).toReal from ENNReal.toReal_nonneg)]

/-- No additional regularity is assumed about the limit. -/
theorem density_lip (hl : WindowLimit c p σ ℓ) : DensityLip c ℓ := by
  let : ConnectedSpace (space c).M := c.targetConn
  let : TopologicalSpace.MetrizableSpace (space c).M := Manifold.metrizableSpace (𝓡 n) _
  intro a
  have hab : (1/2 : ℝ) ≤ 2 := by norm_num
  let U := Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target
  let f := fun q : ℝ × E₀ => perelmanDensity N₀ q.1 (ℓ (projIcc (1/2) 2 hab q.1))
    ((extChartAt (𝓡 n) a).symm q.2)
  have hh : LocallyLipschitzOn U f :=
    (locallyLipschitzOn_perelmanDensity_in_chart_of_spacetime_bounds
      (reference c) (space c).basepoint hab (fun z => ℓ z.2 z.1)
      (joint_slope c p hl) a N₀).mono (fun z hz => ⟨show 0 < z.1 from
        lt_trans (by norm_num : (0:ℝ) < 1/2) hz.1.1,hz.2⟩)
  have he : U.domRestrict (chartWeight c ℓ a) = U.domRestrict f := by
    funext z
    change chartWeight c ℓ a z = f z
    dsimp only [f,chartWeight]
    rw [projIcc_of_mem hab (Ioo_subset_Icc_self z.property.1)]
  change LocallyLipschitzOn U (chartWeight c ℓ a)
  rw [locallyLipschitzOn_iff_restrict,he]
  exact hh.restrict

theorem limit_weak_le (hl : WindowLimit c p σ ℓ)
    (a : (space c).M) {φ : ℝ × E₀ → ℝ}
    (hφ : LocallyLipschitzOn (Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target)
    (hφ0 : ∀ x, 0 ≤ φ x) : spacePair c ℓ a φ ≤ timePair c ℓ a φ :=
  weak_le_of_lip c p hl (density_lip c p hl) a hφ hφc hφs hφ0

theorem shrinker_of_weak_eq (hl : WindowLimit c p σ ℓ)
    {f : (space c).M → ℝ} (he : ℓ 1 = f) (hw : WeakHeat c ℓ) :
    ∃ h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f,
      gradientRicciSoliton (space c).metric ⟨f,h⟩ 1 ∧
      hamiltonNormalized (space c).metric ⟨f,h⟩ 1 :=
  shrinker_at_one_of_weak c p hl he (density_lip c p hl) hw

end RealBackward
end AncientKRF
end

/-! # Linear spatial bound for the logarithmic derivative of the limit density -/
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
open DifferentialGeometry.Geometry.Operator
local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀

variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
  {K D r : ℝ}

theorem length_gradient (hl : WindowLimit c p σ ℓ)
    (k : Propagation.Cap F K) (hc : TimeCorrection F D)
    (hr : r ∈ Icc (1/2 : ℝ) 2) (x : (space c).M) :
    normGradSqFun ((limit c).metric (-r)) (ℓ r) x ≤
      144 * (ℓ r x + (D+K^2+1)) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let g := (limit c).metric (-r)
  let Q := D+K^2+1
  let f := ℓ r + (fun _ : (space c).M => Q)
  let C : ℝ≥0 := ⟨6,by norm_num⟩
  have hf (z : (space c).M) : 0 ≤ f z := by
    have hD := hc.1
    exact add_nonneg (window_nonneg c p hl hr z) (show 0 ≤ D+K^2+1 by positivity)
  have hs (y z : (space c).M) : edist (Real.sqrt (f y)) (Real.sqrt (f z)) ≤
      (C : ℝ≥0∞) * riemannianEDistOf g y z := by
    have h := limit_sqrt_slice c p hl k hc hr y z
    have hu := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)] at hu
    rw [edist_dist,Real.dist_eq,ENNReal.coe_nnreal_eq]
    exact hu
  have hgr := Gradient.grad_norm_sq_le_of_sqrt_lipschitz g hf hs x
  change g.inner x (gradFun g (ℓ r) x) (gradFun g (ℓ r) x) ≤ 144 * f x
  by_cases hd : MDifferentiableAt (𝓡 n) 𝓘(ℝ,ℝ) (ℓ r) x
  · have he : gradFun g f x = gradFun g (ℓ r) x := by
      unfold f
      rw [Operator.gradFun_add g hd (mdifferentiableAt_const (c := Q)),Operator.gradFun_const,add_zero]
    rw [he,show 4*(C:ℝ)^2 = 144 by change 4*(6:ℝ)^2 = 144; norm_num] at hgr
    exact hgr
  · rw [gradFun_eq_zero_of_mfderiv_eq_zero g _ (mfderiv_zero_of_not_mdifferentiableAt hd)]
    simp only [map_zero]
    exact mul_nonneg (by norm_num) (hf x)

/-- Pointwise bound matched to the distance cutoff flux theorem, including
points where the potential does not have a manifold derivative. -/
theorem density_gradient (hl : WindowLimit c p σ ℓ) :
    ∃ C : ℝ≥0, ∀ r ∈ Icc (1/2 : ℝ) 2, ∀ x : (space c).M,
      Real.sqrt (normGradSqFun ((limit c).metric (0-r)) (perelmanDensity N₀ r (ℓ r)) x) ≤
        C * (1 + (riemannianEDistOf (reference c) (space c).basepoint x).toReal) *
          perelmanDensity N₀ r (ℓ r) x := by
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay B.decay
  obtain ⟨D,hc⟩ := time_correction B.control B.decay
  obtain ⟨H,hH,hb⟩ := shifted_growth c p hl k hc
  refine ⟨⟨12*H,by positivity⟩,fun r hr x => ?_⟩
  rw [zero_sub]
  let u := perelmanDensity N₀ r (ℓ r) x
  let d := (riemannianEDistOf (reference c) (space c).basepoint x).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hu : 0 < u := mul_pos (prefactor_pos _ (by linarith only [hr.1] : 0 < r)) (Real.exp_pos _)
  have hg := length_gradient c p hl k hc hr x
  have he : normGradSqFun ((limit c).metric (-r)) (perelmanDensity N₀ r (ℓ r)) x =
      u^2 * normGradSqFun ((limit c).metric (-r)) (ℓ r) x :=
    density_grad_sq _ N₀ r (ℓ r) x
  rw [he]
  change _ ≤ 12*H*(1+d)*u
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hb' : ℓ r x + (D+K^2+1) ≤ (H*(1+d))^2 := (Real.sqrt_le_iff.mp (hb r hr x)).2
  calc
    _ ≤ u^2 * (144 * (H*(1+d))^2) := mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_left hb' (by norm_num))) (sq_nonneg _)
    _ = _ := by ring

end RealBackward
end AncientKRF
end

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowDensityFlux.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # Integrable mass in a fixed volume form on the closed time interval -/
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
set_option maxHeartbeats 660000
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
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Chart

local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀
local notation "W₀" => Icc (1/2 : ℝ) 2
variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
local instance : MeasurableSpace (space c).M := borel (space c).M
local instance : BorelSpace (space c).M := ⟨rfl⟩


theorem ratio_pos (r : W₀) : (0:ℝ) < r :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) r.property.1

omit [ConnectedSpace M] in
theorem density_potential_cont (hl : WindowLimit c p σ ℓ) :
    Continuous (fun z : W₀ × (space c).M => ℓ z.1 z.2) := by
  have hh := hl.2.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd) (fun z => ⟨z.1.property,mem_univ z.2⟩)
  exact hh

omit [ConnectedSpace M] in
theorem density_total (hmass : WindowMass c p ℓ) (r : W₀) :
    (∫⁻ x, ENNReal.ofReal (perelmanDensity N₀ r (ℓ r) x)
      ∂riemannianVolumeMeasure (𝓡 n) (space c).M ((limit c).metric (0-r))) =
        asymptoticReducedVolume F.S 0 p := by
  rw [zero_sub,finrank_euclideanSpace_fin]
  exact density_integral c p hmass r.property

theorem integrable_density (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (μ : MeasureTheory.Measure (W₀)) [IsFiniteMeasure μ]
    (R : SmoothRiemannianMetric (𝓡 n) (space c).M) :
    Integrable (fun z : W₀ × (space c).M =>
      Analysis.Integration.Measure.riemannianVolumeDensity R ((limit c).metric (0 - z.1)) z.2 *
        perelmanDensity (N₀) z.1 (ℓ z.1) z.2)
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) := by
  have hρ := Analysis.Integration.Measure.riemannianVolumeDensity_family_continuousOn R (limit c).metric
    (full c).solution.smoothMetric.chartGramMatrix_continuousOn_carrier
  have hp : Continuous (fun z : W₀ × (space c).M => (0 - (z.1 : ℝ),z.2)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hρc := hρ.comp_continuous hp
    (fun z => ⟨show 0 - (z.1 : ℝ) < 0 from sub_neg.mpr (ratio_pos z.1), mem_univ _⟩)
  have hu : Continuous (fun z : W₀ × (space c).M =>
      perelmanDensity (N₀) z.1 (ℓ z.1) z.2) := by
    unfold perelmanDensity perelmanDensityPrefactor
    apply Continuous.mul
    · apply Continuous.rpow_const
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      intro z
      exact Or.inl (mul_ne_zero (mul_ne_zero (show (4:ℝ) ≠ 0 by norm_num) Real.pi_ne_zero)
        (ne_of_gt (ratio_pos z.1)))
    · exact Real.continuous_exp.comp (density_potential_cont c p hl).neg
  have hw := (hρc.mul hu).aestronglyMeasurable
    (μ := μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R))
  apply Analysis.Integration.Measure.integrable_prod_volumeDensity_smul_of_lintegral_norm_le μ R
    (fun theta => (limit c).metric (0 - theta))
    (fun z => perelmanDensity (N₀) z.1 (ℓ z.1) z.2) hw
    (C := 1) ENNReal.one_ne_top
  filter_upwards [] with theta
  have htheta : 0 < (theta : ℝ) := ratio_pos theta
  have hnonneg (x : (space c).M) : 0 ≤ perelmanDensity (N₀) theta
      (ℓ theta) x := by
    exact (mul_pos (prefactor_pos _ htheta) (Real.exp_pos _)).le
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  exact (density_total c p hmass theta).le.trans
    ((asymptoticReducedVolume_le_redVolume F.S 0 p one_pos).trans
      (volume_le_one B.control le_rfl p one_pos))

end RealBackward
end AncientKRF
end
