import KRFSpacetime.Comparison

/-! # Space-time extraction on a refinement of the marked-slice sequence

Extend in time by clamping to the window. This puts the extraction on
the product of the limiting manifold and the whole real line. The maps
only have to be regular on each fixed compact set for large indices.
-/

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

private def clipTime (r : ℝ) := max (1/2 : ℝ) (min r 2)

private theorem clip_mem (r : ℝ) : clipTime r ∈ Icc (1/2 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem clip_eq {r : ℝ} (hr : r ∈ Icc (1/2 : ℝ) 2) : clipTime r = r := by
  rw [clipTime, min_eq_left hr.2, max_eq_right hr.1]

private theorem clip_le (r s : ℝ) : |clipTime r - clipTime s| ≤ dist r s := by
  rw [Real.dist_eq]
  unfold clipTime
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  refine max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- An arbitrary prior subsequence is allowed. Both the limiting flow and
the spatial comparison maps stay fixed. -/
theorem extract_window (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (ℓ : ℝ → (space c).M → ℝ), StrictMono φ ∧
      WindowLimit c p (ψ ∘ φ) ℓ := by
  let P := space c
  let : PseudoMetricSpace P.M := anchorMetric c
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) P.M
  let q : ℝ × P.M := (1,P.basepoint)
  let u := fun (i : ℕ) (z : ℝ × P.M) => L c p i (clipTime z.1) z.2
  have sndBall {R : ℝ} {x : ℝ × P.M} (hx : x ∈ Metric.closedBall q R) :
      x.2 ∈ Metric.closedBall P.basepoint R :=
    (le_max_right (dist x.1 q.1) (dist x.2 q.2)).trans
      (show max (dist x.1 q.1) (dist x.2 q.2) ≤ R from hx)
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay B.sol.typeI_bound
  have uniform (R : ℝ) (hr : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
      ∃ d > (0:ℝ), ∀ i, AnchorControl c R i →
        ∀ x ∈ Metric.closedBall q R, ∀ y ∈ Metric.closedBall q R,
          dist x y < d → dist (u i x) (u i y) < ε := by
    obtain ⟨η,hη,hm⟩ := joint_modulus B.sol k (2*R) hε
    refine ⟨η/2,half_pos hη,?_⟩
    intro i hi x hx y hy he
    rw [Prod.dist_eq,max_lt_iff] at he
    exact hm 0 le_rfl _ (B.pos (index c i)) p (compare c i x.2) (compare c i y.2)
      _ (clip_mem x.1) _ (clip_mem y.1)
      (anchor_radius c p hp hr hi x.2 (sndBall hx)) (anchor_radius c p hp hr hi y.2 (sndBall hy))
      ((clip_le _ _).trans (by linarith only [he.1,hη]))
      ((hi x.2 (sndBall hx) y.2 (sndBall hy)).trans (by linarith only [he.2]))
  have hc (R : ℝ) (hr : 0 ≤ R) :
      ∀ᶠ i in atTop, ContinuousOn (u (ψ i)) (Metric.closedBall q R) := by
    filter_upwards [hψ.tendsto_atTop.eventually (anchor_control c R hr)] with i hi
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨d,hd,hu⟩ := uniform R hr ε hε
    exact ⟨d,hd,fun y hy hdist => hu _ hi y hy x hx hdist⟩
  have hb (x : ℝ × P.M) : ∃ C : ℝ, ∀ᶠ i in atTop, |u (ψ i) x| ≤ C := by
    let R := dist x.2 P.basepoint
    have hr : 0 ≤ R := dist_nonneg
    refine ⟨K^2+(windowFactor K * (2*R))^2/4,?_⟩
    filter_upwards [hψ.tendsto_atTop.eventually (anchor_control c R hr)] with i hi
    exact window_bound B.sol k le_rfl (B.pos (index c (ψ i))) p (compare c (ψ i) x.2)
      (anchor_radius c p hp hr hi x.2 (Metric.mem_closedBall.mpr le_rfl)) (clip_mem x.1)
  obtain ⟨φ,g,hφ,hg⟩ := exhaust_ascoli q (fun i => u (ψ i)) hc hb (by
    intro R hr ε hε
    obtain ⟨d,hd,hu⟩ := uniform R hr.le ε hε
    exact ⟨d,hd,hψ.tendsto_atTop.eventually
      ((anchor_control c R hr.le).mono fun i hi => hu i hi)⟩)
  refine ⟨φ,fun t x => g (t,x),hφ,hψ.comp hφ,g.continuous.continuousOn,?_⟩
  intro A hA
  apply (hg _ (isCompact_Icc.prod hA)).congr
  refine Eventually.of_forall fun i z hz => ?_
  change L c p (ψ (φ i)) (clipTime z.1) z.2 = L c p (ψ (φ i)) z.1 z.2
  rw [clip_eq hz.1]

/-- Preserve the exact H03 potential at τ = 1, including its additive constant. -/
theorem spacetime_potential (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)) (hf : AtOne c p ψ f) :
    ∃ (φ : ℕ → ℕ) (ℓ : ℝ → (space c).M → ℝ),
      StrictMono φ ∧ WindowLimit c p (ψ ∘ φ) ℓ ∧ ℓ 1 = ⇑f := by
  obtain ⟨φ,ℓ,hφ,hℓ⟩ := extract_window c p hp hf.1
  refine ⟨φ,ℓ,hφ,hℓ,?_⟩
  funext x
  have h1 : (1:ℝ) ∈ Icc (1/2 : ℝ) 2 := by norm_num
  have hu := (hℓ.2.2 {x} isCompact_singleton).tendsto_at
    (x := (1,x)) ⟨h1,mem_singleton x⟩
  have hv := ((hf.2 {x} isCompact_singleton).tendsto_at (mem_singleton x)).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique hu hv

end Backward
end AncientKRF
end
