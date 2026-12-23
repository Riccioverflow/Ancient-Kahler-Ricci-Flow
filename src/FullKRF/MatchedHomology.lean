import FullKRF.MatchedLeaves
import FullKRF.ModelUniform

/-! # Lemma 3.11 for the near identifications of Lemma 3.10 -/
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

open FormPower DifferentialGeometry.Topology
namespace MarkedChart
omit [SigmaCompactSpace M]
variable {m : ℕ} {a ε r : ℝ} {x y : M}
variable {P : MarkedChart G J x m κ ε} {Q : MarkedChart G J y m κ ε}
    {i : Fin P.P.count} {j : Fin Q.P.count} {S : P.Leaf i} {T : Q.Leaf j}

def NearMatch.Conclusion (B : NearMatch S T r) : Prop :=
  P.SamePeriod Q i j ∧ ∀ p ∈ P.V, ∀ q ∈ Q.V,
    ∃ (U : P.Leaf i) (V : Q.Leaf j), U.base.val = p ∧ V.base.val = q ∧
      U.map.Homotopic (V.map.comp B.identification) ∧
      (∀ d : ℕ, integralSingularHomologyMap d U.map =
        integralSingularHomologyMap d (V.map.comp B.identification)) ∧
      period (P.P.kahler i) (P.P.dim i) G J U.map =
        period (Q.P.kahler j) (Q.P.dim j) G J V.map

theorem NearMatch.conclusion (B : NearMatch S T r)
    (D : ShortArc.NormalData Q.D.H r) (hr : r ≤ 1)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m (a/2))
    (hi : a ≤ P.P.s i) (hj : a/2 ≤ Q.P.s j) (k : IsKahler G J) :
    B.Conclusion := by
  have h := half_pos ha
  have hi' := (half_le_self ha.le).trans hi
  refine ⟨B.same_period D hr h hs hi' hj k,?_⟩
  intro p hp q hq
  let U := Leaf.through P i h hs hi' hp
  let V := Leaf.through Q j h hs hj hq
  exact ⟨U,V,rfl,rfl,B.all_leaves D hr h hs hi' hj k U V⟩

end MarkedChart

/-- Both tolerances are uniform over the charts. The near identification
is the input from 3.10, with no assumptions on normal radii or periods. -/
theorem lemma_3_11 (m : ℕ) (hκ : 0 < κ) {a : ℝ} (ha : 0 < a) :
    ∃ r b : ℝ, 0 < r ∧ 0 < b ∧
    ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
      {J : TangentJ (𝓡 n) M} {x y : M} {ε : ℝ}
      {P : MarkedChart G J x m κ ε} {Q : MarkedChart G J y m κ ε}
      {i : Fin P.P.count} {j : Fin Q.P.count} {S : P.Leaf i} {T : Q.Leaf j},
      ε ≤ b → a ≤ P.P.s i → a/2 ≤ Q.P.s j → IsKahler G J →
        ∀ B : MarkedChart.NearMatch S T r, B.Conclusion := by
  obtain ⟨r,hr,hr',h⟩ := ShortArc.normal_models.{u} m hκ
  refine ⟨r,tubeThreshold m (a/2),hr,tubeThreshold_pos _ _,?_⟩
  intro d X _ _ _ _ H K x y ε P Q i j S T hs hi hj k B
  obtain ⟨D⟩ := h d Q.D.Y Q.D.H Q.D.K Q.D.model
  exact B.conclusion D hr' ha hs hi hj k

end Paper
end AncientKRF
end
