import FullKRF.ProductMarking
import FullKRF.NearAtlas

/-! # From the geometric matching of Lemma 3.10 to paired chart periods -/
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

variable {m : ℕ} {ε : ℝ} {x y : M}

namespace MarkedChart
omit [SigmaCompactSpace M]

def HolomorphicMatch (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J y m κ ε)
    (i : Fin P.P.count) (j : Fin Q.P.count) (r : ℝ) : Prop :=
  |Q.P.s j / P.P.s i - 1| < r ∧
  ∃ f : (P.P.B i).X ≃ₘ⟮𝓡 (P.P.B i).d,𝓡 (Q.P.B j).d⟯ (Q.P.B j).X,
    pullbackMetricCross (Q.normalized j) f = P.normalized i ∧
    ∀ z v, mfderiv (𝓡 (P.P.B i).d) (𝓡 (Q.P.B j).d) f z (P.P.K i z v) =
      Q.P.K j (f z) (mfderiv (𝓡 (P.P.B i).d) (𝓡 (Q.P.B j).d) f z v)

def Matching (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J y m κ ε)
    (z : M) (a r : ℝ) : Prop :=
  ∃ f : {i // a ≤ P.P.s i} → Fin Q.P.count, Function.Injective f ∧
    ∀ i, a/2 ≤ Q.P.s (f i) ∧ P.HolomorphicMatch Q i.val (f i) r ∧
      ∃ (S : P.Leaf i.val) (T : Q.Leaf (f i)),
        S.base.val = z ∧ T.base.val = z ∧ Nonempty (NearMatch S T r)

end MarkedChart

/-- Lemma 3.10 concerns a local comparison of two charts. The ambient
Kähler manifold need not be complete or connected. -/
def OverlapMatching (m : ℕ) (κ : ℝ) : Prop :=
  ∀ a r : ℝ, 0 < a → a < 1 → 0 < r → ∃ b : ℝ, 0 < b ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ b →
    ∀ (n : ℕ), n = 2*m →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M),
      IsKahler G J → ∀ x y : M,
      ∀ (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J y m κ ε),
      ProductMarking P.D.K m κ P.P → ProductMarking Q.D.K m κ Q.P →
        ∀ z ∈ P.W ∩ Q.W, P.Matching Q z a r

theorem OverlapMatching.approximate (h : OverlapMatching.{u} m κ) :
    ApproximateMatches.{u} m κ := by
  intro a r ha ha' hr
  obtain ⟨b,hb,hb'⟩ := h a r ha ha' hr
  refine ⟨b,hb,?_⟩
  intro ε c he hs _ n hn X _ _ _ _ _ _ H L _ k hhigh
  have hm (z : {x // c ≤ metricScalarAt H x}) :
      ∃ P : MarkedChart H L z.val m κ ε, ProductMarking P.D.K m κ P.P := by
    obtain ⟨C⟩ := hhigh z.val z.property
    obtain ⟨P,_,hP⟩ := C.mark
    exact ⟨P,hP⟩
  choose P hP using hm
  refine ⟨P,?_⟩
  intro x y z hz
  obtain ⟨f,hf,hh⟩ :=
    hb' ε he hs n hn X H L k x y (P x) (P y) (hP x) (hP y) z hz
  exact ⟨f,hf,fun i => ⟨(hh i).1,(hh i).2.2⟩⟩

theorem OverlapMatching.uniform (h : OverlapMatching.{u} m κ) (hκ : 0 < κ) :
    UniformMatches.{u} m κ := h.approximate.uniform hκ

end Paper
end AncientKRF
end
