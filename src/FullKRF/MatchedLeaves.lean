import FullKRF.LeafMatch

/-! # Transport between arbitrary leaves of matched factors -/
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
variable {m : ℕ} {a ε : ℝ} {x y z : M}
open FormPower
namespace MarkedChart
omit [SigmaCompactSpace M]

open ShortArc
open DifferentialGeometry.Topology
variable {P : MarkedChart G J x m κ ε} {Q : MarkedChart G J y m κ ε}
    {i : Fin P.P.count} {j : Fin Q.P.count} {r : ℝ}
    {S : P.Leaf i} {T : Q.Leaf j}


namespace NearMatch
variable (B : NearMatch S T r)

include B in
theorem same_period (D : NormalData Q.D.H r) (hr : r ≤ 1)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m a)
    (hi : a ≤ P.P.s i) (hj : a ≤ Q.P.s j) (k : IsKahler G J) :
    P.SamePeriod Q i j := by
  unfold SamePeriod
  rw [P.atPoint_const k ha hs i hi P.center S.base (P.W_subset_V P.W_center) S.inside,
    Q.atPoint_const k ha hs j hj Q.center T.base (Q.W_subset_V Q.W_center) T.inside]
  exact B.period_base D hr ha hs hj k

/-- The homotopy and period conclusions of Lemma 3.11 for every pair of leaves,
provided the transition is closer than the target normal radius. -/
theorem all_leaves (D : NormalData Q.D.H r) (hr : r ≤ 1)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m a)
    (hi : a ≤ P.P.s i) (hj : a ≤ Q.P.s j) (k : IsKahler G J)
    (U : P.Leaf i) (V : Q.Leaf j) :
    U.map.Homotopic (V.map.comp B.identification) ∧
      (∀ q : ℕ, integralSingularHomologyMap q U.map =
        integralSingularHomologyMap q (V.map.comp B.identification)) ∧
      period (P.P.kahler i) (P.P.dim i) G J U.map =
        period (Q.P.kahler j) (Q.P.dim j) G J V.map := by
  have h₁ := U.homotopic S ha hs hi
  have h₂ := (T.homotopic V ha hs hj).comp (ContinuousMap.Homotopic.refl B.identification)
  have h₃ := (h₁.trans (B.base_homotopy D hr ha hs hj)).trans h₂
  refine ⟨h₃,fun q => integralSingularHomologyMap_homotopic q h₃,?_⟩
  rw [U.period_map,V.period_map,P.atPoint_const k ha hs i hi _ _ U.inside S.inside,
    Q.atPoint_const k ha hs j hj _ _ V.inside T.inside]
  exact B.period_base D hr ha hs hj k

end NearMatch
end MarkedChart

end Paper
end AncientKRF
end
