import FullKRF.Pick

/-! # Selecting a sequence on expanding parabolic neighborhoods -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

/-- The normalization time lies far enough back for scalar evolution on a
spatially homogeneous limit to contradict the scalar bound of four. -/
def depth (n : ℕ) : ℝ := 4 * (n : ℝ) + 3

theorem depth_pos (n : ℕ) : 0 < depth n := by unfold depth; positivity

/-- The curvature control in this sequence is local. All distances are measured at time zero. -/
structure Blowups (J : TangentJ (𝓡 n) M) (κ : ℝ) where
  flow : ℕ → AncientFlow (𝓡 n) M
  point : ℕ → M
  data : ∀ i, KahlerData (flow i) J κ
  unit : ∀ i, (flow i).S.scalar (-depth n) (point i) = 1
  upper : ∀ i : ℕ, ∀ s ∈ Icc (-(i:ℝ)) 0,
    ∀ y ∈ riemannianClosedBallOf ((flow i).S.metric 0) (point i) i,
    (flow i).S.scalar s y ≤ 4

theorem KahlerData.scalar_unbounded (h : KahlerData F J κ) (hp : ¬ PastBounds F) :
    ∃ b < (0:ℝ), ∀ C : ℝ, ∃ t ≤ b, ∃ x, C < F.S.scalar t x := by
  by_contra! hh
  apply hp
  intro b hb
  obtain ⟨C,hc⟩ := hh b hb
  let c := 2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)^2
  refine ⟨max 0 (c * C),le_max_left _ _,fun t ht x => ?_⟩
  exact (AncientFlow.curvature h.kahler h.bk (ht.trans hb.le) x).2.trans
    ((mul_le_mul_of_nonneg_left (hc t ht x) (by unfold c; positivity : 0 ≤ c)).trans
      (le_max_right _ _))

theorem KahlerData.blowups [ConnectedSpace M] [NeZero n] (h : KahlerData F J κ)
    (hp : ¬ PastBounds F) : Nonempty (Blowups J κ) := by
  obtain ⟨b,hb,hu⟩ := h.scalar_unbounded hp
  choose g p hg hu hb using
    fun i : ℕ => h.pick hb hu (depth_pos n) (Nat.cast_nonneg i)
  exact ⟨⟨g,p,hg,hu,hb⟩⟩

namespace Blowups
variable (B : Blowups J κ)

theorem estimate (i : ℕ) (ht : t ∈ Icc (-(i:ℝ)) 0) (x : M)
    (hx : x ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) i) :
    rmNorm ((B.flow i).S.metric t) x ≤ 8 * (n:ℝ)^2 := by
  have hm := (AncientFlow.curvature (B.data i).kahler (B.data i).bk ht.2 x).2
  rw [finrank_euclideanSpace_fin] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left (B.upper i t ht x hx) (by positivity :
    0 ≤ 2 * (n:ℝ)^2)).trans_eq (by ring))

end Blowups

end Paper
end AncientKRF
end
