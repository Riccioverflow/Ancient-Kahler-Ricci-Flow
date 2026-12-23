import KRFParallel.Kahler

/-!
# Revised Lemma 3.2 up to the eternal Kähler κ-solution

The record below can be used independently of any compactness construction.
The flow equation uses real time and the factor −2. The real rank of the
model determines the exponent in slice noncollapsing.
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

section Definitions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The same J and κ work on every time slice of S. -/
structure EternalKappaSolution (S : SolutionFamily (I := I) (M := M))
    (J : TangentJ I M) (κ : ℝ) : Prop where
  complete : ∀ t, RiemannianMetricComplete (S.metric t)
  smooth : JointSmooth S Set.univ
  equation : ∀ t x (u v : TangentSpace I x),
    HasDerivAt (fun s => (S.metric s).inner x u v)
      (-2 * metricRicciAt (S.metric t) x (vec2 u v)) t
  kahler : ∀ t, IsKahler (S.metric t) J
  bk : ∀ t x, BKAt (S.metric t) J x
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, rmNorm (S.metric t) x ≤ C
  nc : ∀ t, SliceNoncollapsed (S.metric t) κ

/-- The scalar normalization is separate from the definition of a solution. -/
structure ScalarPeak (S : SolutionFamily (I := I) (M := M)) (p : M) : Prop where
  peak : S.scalar 0 p = 1
  bounds : ∀ t x, S.scalar t x ∈ Set.Icc (0:ℝ) 1
  critical : HasDerivAt (fun t => S.scalar t p) 0 0
  nonflat : metricRm04At (S.metric 0) p ≠ 0

end Definitions

namespace Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Blowups F J κ 1)

variable {B} (c : Seed B)

theorem eternal_kappa : EternalKappaSolution (family c) (complex c) κ :=
  ⟨fun t => ⟨complete c t⟩,joint_smooth c,evolution c,kahler c,bk c,
    ⟨2 * (n : ℝ)^2,by positivity,bounded c⟩,noncollapsed c⟩

theorem peak : ScalarPeak (family c) (space c).basepoint :=
  ⟨normalized c,scalar_bounds c,critical c,nonflat c⟩

end Eternal
open Eternal

variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

/-- From the original hypotheses and failure of Type I. There is no
additional assumption on the limit, the charts or the derivatives of J. -/
theorem AncientFlow.KappaSolution.eternal_kahler_limit [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ (B : Blowups F J κ 1) (c : Seed B),
      StrictMono (index c) ∧ Tendsto (B.time ∘ index c) atTop atBot ∧
      (∀ i, Eternal.compare c i (space c).basepoint = B.center (index c i)) ∧
      (∀ j, SmoothTail c j) ∧ SmoothOnCompacts c ∧
      RealLimit c ∧ AlgebraicLimit c ∧
      EternalKappaSolution (family c) (complex c) κ ∧
      ScalarPeak (family c) (space c).basepoint ∧
      (ancient c).KappaSolution (complex c) κ := by
  obtain ⟨B,c,hi,ht,hb,hs,hc,hr,ha⟩ := h.eternal_limit fail
  exact ⟨B,c,hi,ht,hb,hs,hc,hr,ha,eternal_kappa c,peak c,kappa c⟩

end AncientKRF
