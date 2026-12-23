import KRFEternal.Bisection

/-!
# Lemma 3.2 of the revised manuscript, the eternal limit

This is a complete real Ricci flow with an algebraic complex structure at
every point. No smoothness or parallelism of that field is asserted here.
-/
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
namespace Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Blowups F J κ 1)

variable {B} (c : Seed B)

/-- At the marked point the origin of time is a genuine critical time. -/
theorem critical :
    HasDerivAt (fun t => Blowups.scalar (flow c) t (flow c).basepoint) 0 0 := by
  let f := fun t => Blowups.scalar (flow c) t (flow c).basepoint
  have h : IsLocalMax f 0 := by
    exact Eventually.of_forall fun t => (scalar_bounds c t (flow c).basepoint).2.trans_eq
      (normalized c).symm
  have hd : DifferentiableAt ℝ f 0 := differentiableWithinAt_univ.mp
    ((solves c).scalarTime (t := 0) (K := Set.univ) (Set.mem_univ _)
      (fun _ _ => Set.mem_univ _) (space c).basepoint)
  simpa only [h.deriv_eq_zero] using hd.hasDerivAt

/-- Conclusions that do not use any complex structure on the limit. -/
structure RealLimit : Prop where
  connected : ConnectedSpace (space c).M
  solution : DifferentialGeometry.RicciFlow.IsSolutionOn (family c) (RealTimeInterval.univ 0)
  complete : ∀ t, MetricComplete ((flow c).atTime t)
  noncollapsed : ∀ t, SliceNoncollapsed (metric c t) κ
  initial : metric c 0 = (space c).metric
  marked : Blowups.scalar (flow c) 0 (flow c).basepoint = 1
  nonflat : metricRm04At (metric c 0) (space c).basepoint ≠ 0
  critical : HasDerivAt (fun t => Blowups.scalar (flow c) t (flow c).basepoint) 0 0
  scalar : ∀ t x, Blowups.scalar (flow c) t x ∈ Set.Icc (0:ℝ) 1
  ricci : ∀ t x (v : V c x), 0 ≤ metricRicciAt (metric c t) x (vec2 v v)
  pinching : ∀ t x, rmNorm (metric c t) x ≤ 2 * (n:ℝ)^2 * metricScalarAt (metric c t) x
  bounded : ∀ t x, rmNorm (metric c t) x ≤ 2 * (n:ℝ)^2

/-- The single field `complex c` is used at every time. This proposition
deliberately separates the purely algebraic conclusions from parallelism. -/
structure AlgebraicLimit : Prop where
  fiber_limit : ∀ x (v : V c x),
    Tendsto (fun i => pulledJ c i x v) LinearLimit.L (𝓝 (complex c x v))
  square : ∀ x (v : V c x), complex c x (complex c x v) = -v
  orthogonal : ∀ t x (v w : V c x),
    (metric c t).inner x (complex c x v) (complex c x w) = (metric c t).inner x v w
  identities : ∀ t x, KahlerIdentities (paperRm (metric c t) x) (complex c x)
  bisectional : ∀ t x, BKAt (metric c t) (complex c) x

theorem real_limit (hc : ConnectedSpace (space c).M) : RealLimit c :=
  ⟨hc,solves c,complete c,noncollapsed c,initial c,normalized c,nonflat c,critical c,
    scalar_bounds c,ricci c,pinching c,bounded c⟩

theorem algebraic_limit : AlgebraicLimit c :=
  ⟨complex_limit c,square c,orthogonal c,identities c,bk c⟩

end Eternal

open Eternal

variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

/-- Revised Lemma 3.2, conditional on failure of Type I.
All time windows and the fiber limit use the *same* diagonal sequence. -/
theorem AncientFlow.KappaSolution.eternal_limit [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ (B : Blowups F J κ 1) (c : Seed B),
      StrictMono (index c) ∧ Tendsto (B.time ∘ index c) atTop atBot ∧
      (∀ i, Eternal.compare c i (space c).basepoint = B.center (index c i)) ∧
      (∀ j, SmoothTail c j) ∧ SmoothOnCompacts c ∧
      RealLimit c ∧ AlgebraicLimit c := by
  obtain ⟨B⟩ := h.blowups fail zero_lt_one
  obtain ⟨c,hc⟩ := seed_exists B
  exact ⟨B,c,increasing c,(B.escape h.bounded).comp (increasing c).tendsto_atTop,
    centered c,smooth_tail c,smooth_on_compacts c,real_limit c hc,algebraic_limit c⟩

end AncientKRF
