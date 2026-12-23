import KRFRank.Obstruction
import KRFRank.Classification

/-! # Classification for exact or uniformly comparable exact Kähler forms -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

open Sphere


/-- On any sequence escaping to the remote past, a uniformly bounded
distortion to exact fundamental forms forces the entire solution to be flat.
Both the comparison metric and its primitive may vary with the time. -/
theorem euclidean_of_comparable_exact (h : F.KappaSolution J κ)
    {D : ℝ} (hd : 0 < D)
    (hf : ∃ᶠ T : ℝ in atTop, ∃ q, ExactForm q J ∧ DistortionBound (F.S.metric (-T)) q D) :
    ∀ p, ComplexEuclidean F J p := by
  rcases flat_or_slices h with hflat | hs
  · exact hflat
  intro p
  let ε := 1 / (4 * D)
  have he : D * ε < 1/2 := by
    have hh : D * ε = 1/4 := by unfold ε; field_simp
    rw [hh]
    norm_num
  obtain ⟨T,⟨q,hq,hb⟩,hT,d,_,_,C,f,_,_,h2,_,_,hc,_,ha⟩ :=
    (hf.and_eventually (hs p ε (by unfold ε; positivity))).exists
  exact (ha.not_exact h2 (hb.dilate hT) he hq).elim

theorem euclidean_of_exact (h : F.KappaSolution J κ)
    (hf : ∃ᶠ T : ℝ in atTop, ExactForm (F.S.metric (-T)) J) :
    ∀ p, ComplexEuclidean F J p := by
  apply euclidean_of_comparable_exact h zero_lt_one
  refine hf.mono fun T hT => ⟨_,hT,fun x => ⟨1,zero_lt_one,fun v => ?_⟩⟩
  simp

theorem flat_or_nonexact (h : F.KappaSolution J κ) :
    (∀ p, ComplexEuclidean F J p) ∨
      ∀ᶠ T : ℝ in atTop, ¬ ExactForm (F.S.metric (-T)) J := by
  by_cases hf : ∃ᶠ T : ℝ in atTop, ExactForm (F.S.metric (-T)) J
  · exact Or.inl (euclidean_of_exact h hf)
  exact Or.inr (not_frequently.mp hf)

end Backward

open Backward
open scoped Eternal
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}


variable [ConnectedSpace M]

theorem AncientFlow.KappaSolution.theorem_3_3_of_exact (h : F.KappaSolution J κ)
    (hf : ∃ᶠ T : ℝ in atTop, ExactForm (F.S.metric (-T)) J) : Classification F J :=
  Or.inl (euclidean_of_exact h hf)

end AncientKRF
end
