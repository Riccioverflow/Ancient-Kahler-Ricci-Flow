import KRFRank.ProductLimit
import KRFRank.Small

/-! # Uniform small Ricci directions throughout parabolic balls -/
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
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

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

open DifferentialGeometry.Geometry.Metric.Convergence


open Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false

theorem noncompact_dim (h : F.KappaSolution J κ) (hc : ¬ CompactSpace M) (p : M) : 2 ≤ n := by
  have hn : n ≠ 0 := by
    intro hz
    let : Subsingleton M := Whole.point (𝓡 n) M (by simpa using hz)
    exact hc (isCompact_univ_iff.mp Set.finite_univ.isCompact)
  obtain ⟨a,ha⟩ := Sphere.kahler_even (h.kahler 0 le_rfl) p
  omega

omit [ConnectedSpace M] in
theorem small_flat (hn : 2 ≤ n) {y : M} (hf : ComplexEuclidean F J y)
    {T a : ℝ} (ht : 0 < T) (ha : 0 < a) : SmallSpace F y T a 2 := by
  obtain ⟨m,_,e,he,_,hg⟩ := hf
  subst y
  refine ⟨⊤,?_,?_⟩
  · rw [finrank_top]
    change 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    simpa using hn
  intro w _ hw
  obtain ⟨v,rfl⟩ := (e.mfderivToContinuousLinearEquiv (by decide) 0).surjective w
  have hr := ricciTensor_pullbackCross (F.S.metric (-T)) e 0 v v
  rw [hg (-T) (neg_nonpos.mpr ht.le),euclideanMetric_ricciTensor] at hr
  apply lt_of_eq_of_lt _ (mul_pos ha ((F.S.metric (-T)).pos _ _ hw))
  exact (congrArg (T * ·) hr.symm).trans (mul_zero _)

/-- At every point in the expanding ball there is a real subspace of
dimension at least two. The bound holds on its entire unit sphere. -/
theorem degenerates_on_balls (h : F.KappaSolution J κ) (hc : ¬ CompactSpace M)
    (p : M) (R : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, ∀ y, Harnack.Height.radius F.S p (-T) y ≤ R * Real.sqrt T →
      SmallSpace F y T a 2 := by
  have hd := noncompact_dim h hc p
  by_contra! hb
  choose T hT y hy hy' using fun i : ℕ => frequently_atTop.mp hb ((i:ℝ)+1)
  have ht (i) : 0 < T i := lt_of_lt_of_le (by positivity) (hT i)
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hT i)) tendsto_natCast_atTop_atTop
  rcases flat_or_marked_blowdown h p ht hu with hf | ⟨_,_,c,f,W,hl⟩
  · exact hy' 0 (small_flat hd (hf _) (ht 0) ha)
  obtain ⟨_,_,d,k,_,_,_,_,he,_,_,_,hr,hk,_⟩ := hl.product h
  have hk' : k ≠ 0 := mt hk.mpr hc
  have hdim (x) : ricciRank (space c).metric x + 2 ≤ n := by
    rw [hr x]
    omega
  obtain ⟨i,hi⟩ := (small_limit_ball c hdim R ha).exists
  let j := c.compactness.subseq i
  apply hy' j
  apply hi
  rw [anchor_metric,slice_radius,zero_sub]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (ht j))).mpr (hy j)

/-- The same estimate works for balls measured at the terminal time. -/
theorem degenerates_on_terminal_balls (h : F.KappaSolution J κ) (hc : ¬ CompactSpace M)
    (p : M) (R : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, ∀ y, Harnack.Height.radius F.S y 0 p ≤ R * Real.sqrt T →
      SmallSpace F y T a 2 := by
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay h.typeI
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa using noncompact_dim h hc p
  let D := distortion (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K
  filter_upwards [degenerates_on_balls h hc p (R+D) ha,eventually_gt_atTop (0:ℝ)] with T hT ht y hy
  apply hT
  have hg := additive_growth h k hk hd le_rfl ht p y
  rw [zero_sub] at hg
  rw [add_mul]
  apply hg.trans
  apply add_le_add _ le_rfl
  unfold Harnack.Height.radius
  rw [riemannianEDistOf_comm]
  exact hy

end Backward
end AncientKRF
end
