import KRFRank.AutomaticProduct
import KRFRank.CompactSplit
import KRFRank.ProductInduction

/-! # No isometric splitting of any time slice of a minimal compact counterexample -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {l m : ℕ} {N X : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
  [IsManifold (𝓡 l) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 l) N} {k : SmoothRiemannianMetric (𝓡 m) X}
  {κ δ : ℝ}

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {a : ℝ}
local notation "Iₚ" => ModelWithCorners.prod (𝓡 l) (𝓡 m)

variable [SigmaCompactSpace N] [SigmaCompactSpace X] [SigmaCompactSpace M]
  [ConnectedSpace N] [ConnectedSpace X]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}
  {A : TangentJ (𝓡 l) N} {B : TangentJ (𝓡 m) X}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]

theorem AncientFlow.KappaSolution.no_compact_split (h : F.KappaSolution J κ)
    (hf : ¬ Classification F J) (hmin : ∀ d < n, ¬ CompactFailure.{u} d)
    (b : ℝ) (hb : b ≤ 0) : NoCompactSplit (F.S.metric b) := by
  intro l m _ _ N X _ _ _ _ _ _ _ _ _ _ _ _ g k e he
  let : CompactSpace M := e.surjective.compactSpace e.contMDiff.continuous
  obtain ⟨A,B,hj⟩ := holomorphic_of_positive e he (h.kahler b hb) (h.compact_ricci_positive b hb)
  have hd : l + m = n := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      (e.mfderivToContinuousLinearEquiv (by simp) (Classical.arbitrary (N × X))).toLinearEquiv.finrank_eq
    simpa only [Module.finrank_prod,finrank_euclideanSpace_fin] using hdim
  have hl := NeZero.ne l
  have hm := NeZero.ne m
  exact hf (h.classification_of_compact_split hb e hj he
    (hmin l (by omega)) (hmin m (by omega)))

theorem AncientFlow.KappaSolution.theorem_3_3_of_split_six (h : F.KappaSolution J κ)
    (hd : n = 6) {b : ℝ} (hb : b ≤ 0) (hs : ¬ NoCompactSplit (F.S.metric b)) :
    Classification F J := by
  by_contra hf
  refine hs (h.no_compact_split hf ?_ b hb)
  intro d hd' h'
  exact (show d < 6 by omega).not_ge h'.large.1

theorem CompactFailure.minimal (h : CompactFailure.{u} n) :
    ∃ (d : ℕ) (c : ℝ) (B : RicciFactor.{u} d c), 6 ≤ d ∧ d ≤ n ∧ Even d ∧
      CompactSpace B.N ∧ ¬ Classification B.flow B.complex ∧
      (∀ i < d, ¬ CompactFailure.{u} i) ∧
      ∀ t ≤ 0, NoCompactSplit (B.flow.S.metric t) := by
  classical
  have hex : ∃ i, CompactFailure.{u} i := ⟨n,h⟩
  let d := Nat.find hex
  have hd : CompactFailure.{u} d := Nat.find_spec hex
  have hle : d ≤ n := Nat.find_min' hex h
  have hl : ∀ i < d, ¬ CompactFailure.{u} i := fun _ hi => Nat.find_min hex hi
  obtain ⟨h6,he⟩ := hd.large
  obtain ⟨c,B,hc,hf⟩ := hd
  exact ⟨d,c,B,h6,hle,he,hc,hf,hl,B.solution.no_compact_split hf hl⟩

end AncientKRF
end
