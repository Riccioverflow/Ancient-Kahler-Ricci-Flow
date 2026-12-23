import KRFDrop.Ricci

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace AtInfinity
open scoped Eternal
open Infinity
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Train J κ)

variable {B} (c : Seed B)

open LinearLimit


/-- Strict Ricci positivity at a point is stable for the mapped points,
with a uniform constant. Both forms are compared on the fixed limit fiber. -/
theorem positive_near (x : (space c).M)
    (hp : ∀ v : V c x, v ≠ 0 → 0 < ricciTensor (metric c 0) x v v) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop,
      Slope.Lower ((B.term (index c i)).metric 0) (compare c i x) a := by
  obtain ⟨a,ha,hu⟩ := dominates (g := fun i => pulledForm c i 0 x)
    (G := form (metric c 0) x) (r := fun i => pulledRicci c i x)
    (R := ricForm (metric c 0) x) (pull_converges c 0 x) (ricci_limit c x) hp
  refine ⟨a,ha,?_⟩
  filter_upwards [hu,eventually_bijective c x] with i h hi v
  obtain ⟨w,rfl⟩ := hi.2 v
  exact h w

theorem null (d : Harnack.Steady.Reduction B.S B.h B.p) (u : Slow B) :
    ∃ v : V c (space c).basepoint, v ≠ 0 ∧
      ricciTensor (metric c 0) (space c).basepoint v v = 0 := by
  let x := (space c).basepoint
  let _ := c.sourceConn
  by_contra! hn
  have pos (v : V c x) (hv : v ≠ 0) : 0 < ricciTensor (metric c 0) x v v := by
    have r := ricci c 0 x v
    rw [metricRicciAt_apply_eq_ricciTensor] at r
    exact r.lt_of_ne (Ne.symm (hn v hv))
  obtain ⟨a,ha,hp⟩ := positive_near c x pos
  obtain ⟨i,h,hn⟩ := (hp.and ((increasing c).tendsto_atTop.eventually
    (scaled_degenerates B d u ha))).exists
  rw [show compare c i x = B.center (index c i) from centered c i] at h
  exact hn h

end AtInfinity
end AncientKRF
