import FullKRF.Paper313
import FullKRF.MatchedHomology
import FullKRF.VanishingTolerance

/-! # One matching and one modulus for Lemmas 3.10 and 3.11 -/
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

/-- Both conclusions use the very same injection and the same identification
of the leaves through the overlap point. -/
def MatchedLeaves (m : ℕ) (κ a ε r : ℝ) : Prop :=
    ∀ (n : ℕ), n = 2*m →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M),
      IsKahler G J → ∀ x y : M,
      ∀ (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J y m κ ε),
      ProductMarking P.D.K m κ P.P → ProductMarking Q.D.K m κ Q.P →
        ∀ z ∈ P.W ∩ Q.W, 
  ∃ f : {i // a ≤ P.P.s i} → Fin Q.P.count, Function.Injective f ∧
    ∀ i, a/2 ≤ Q.P.s (f i) ∧ P.HolomorphicMatch Q i.val (f i) r ∧
      ∃ (S : P.Leaf i.val) (T : Q.Leaf (f i)),
        S.base.val = z ∧ T.base.val = z ∧ ∃ B : MarkedChart.NearMatch S T r, B.Conclusion

theorem lemmas_3_10_3_11 (m : ℕ) (hκ : 0 < κ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ (η : ℝ → ℝ) (b : ℝ), 0 < b ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ b → 0 < η ε ∧ MatchedLeaves.{u} m κ a ε (η ε) := by
  apply vanishing_tolerance (MatchedLeaves.{u} m κ a)
  intro r hr
  obtain ⟨d,b,hd,hb,hperiod⟩ := lemma_3_11.{u} m hκ ha
  obtain ⟨b',hb',hmatch⟩ := lemma_3_10.{u} m κ a (min r d) ha ha' (lt_min hr hd)
  refine ⟨min b b',lt_min hb hb',?_⟩
  intro ε he he' n hn X _ _ _ _ _ G J K x y P Q hP hQ z hz
  obtain ⟨f,hf,hf'⟩ := hmatch ε he (he'.trans (min_le_right _ _)) n hn X G J K x y P Q hP hQ z hz
  refine ⟨f,hf,?_⟩
  intro i
  obtain ⟨hj,⟨hscale,hhol⟩,S,T,hS,hT,⟨B⟩⟩ := hf' i
  let up (s : ℝ) (hs : min r d ≤ s) : MarkedChart.NearMatch S T s :=
    { same := B.same
      e := B.e
      oriented := B.oriented
      domain := B.domain
      close := fun u => lt_of_lt_of_le (B.close u) (ENNReal.ofReal_le_ofReal hs) }
  refine ⟨hj,⟨hscale.trans_le (min_le_left _ _),hhol⟩,S,T,hS,hT,up r (min_le_left _ _),?_⟩
  exact hperiod (he'.trans (min_le_left _ _)) i.property hj K (up d (min_le_right _ _))

end Paper
end AncientKRF
end
