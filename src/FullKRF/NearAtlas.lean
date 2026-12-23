import FullKRF.MatchedHomology
import FullKRF.UniformMatches

/-! # From approximate overlap maps to the uniform period inputs of Proposition 3.12 -/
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

variable {m : ℕ} {x y z : M} {a ε c r : ℝ}

/-- The portion of the approximate identification in Lemma 3.10 used in 3.11.
Neither homology maps nor integrals occur in this definition. -/
def MarkedChart.MatchesAt (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J y m κ ε)
    (z : M) (a r : ℝ) : Prop :=
  ∃ f : {i // a ≤ P.P.s i} → Fin Q.P.count, Function.Injective f ∧
    ∀ i, a/2 ≤ Q.P.s (f i) ∧ ∃ (S : P.Leaf i.val) (T : Q.Leaf (f i)),
      S.base.val = z ∧ T.base.val = z ∧ Nonempty (MarkedChart.NearMatch S T r)

/-- Remaining geometric premise. For each fixed accuracy r the chart tolerance
has to work uniformly over all manifolds and all scalar levels. -/
def ApproximateMatches (m : ℕ) (κ : ℝ) : Prop :=
  ∀ a r : ℝ, 0 < a → a < 1 → 0 < r → ∃ b : ℝ, 0 < b ∧
    ∀ (ε c : ℝ), 0 < ε → ε ≤ b → 0 < c →
    ∀ (n : ℕ), n = 2*m →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M),
      RiemannianMetricComplete G → IsKahler G J → HighModels G J m κ c ε →
      ∃ P : ∀ x : {x // c ≤ metricScalarAt G x}, MarkedChart G J x.val m κ ε,
        ∀ x y, ∀ z ∈ (P x).W ∩ (P y).W, (P x).MatchesAt (P y) z a r

theorem ApproximateMatches.uniform (h : ApproximateMatches.{u} m κ) (hκ : 0 < κ) :
    UniformMatches.{u} m κ := by
  intro a ha ha'
  obtain ⟨r,b,hr,hb,hB⟩ := lemma_3_11.{u} m hκ ha
  obtain ⟨d,hd,hD⟩ := h a r ha ha' hr
  refine ⟨min b d,lt_min hb hd,?_⟩
  intro ε c he hs hc n hn X _ _ _ _ _ _ H K hg k hhigh
  obtain ⟨P,hP⟩ := hD ε c he (le_min_iff.mp hs).2 hc n hn X H K hg k hhigh
  refine ⟨P,?_⟩
  rintro x y ⟨z,hz⟩
  obtain ⟨f,hf,hf'⟩ := hP x y z hz
  refine ⟨f,hf,?_⟩
  intro i
  obtain ⟨hj,S,T,_,_,⟨B⟩⟩ := hf' i
  exact ⟨hj,B.same,(hB (le_min_iff.mp hs).1 i.property hj k B).1⟩

end Paper
end AncientKRF
end
