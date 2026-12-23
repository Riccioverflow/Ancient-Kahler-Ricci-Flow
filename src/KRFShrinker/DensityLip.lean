import KRFShrinker.LimitSlope
import KRFShrinker.Weak
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Lipschitz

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
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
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
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay B.sol.typeI_bound
  obtain ⟨D,hc⟩ := time_correction B.sol B.sol.typeI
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

end Backward
end AncientKRF
end
