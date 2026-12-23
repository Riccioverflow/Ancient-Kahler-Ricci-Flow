import KRFRank.EinsteinTransfer
import KRFRank.EntropyClassification

/-! # One Einstein blowdown suffices in the compact surface case -/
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

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false

variable [CompactSpace M] {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}
  {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {f : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}

open TwoPlanes DifferentialGeometry.Geometry.Operator

theorem Blowdown.classification_of_lower_four (hc : Blowdown F J κ p ht P B f V)
    (h : F.KappaSolution J κ) (hd : n = 4) (hu : Tendsto T atTop atTop)
    (hr : ∀ x w, (1/2:ℝ) * P.metric.inner x w w ≤ ricciTensor P.metric x w w) :
    Classification F J := by
  apply h.theorem_3_3_of_asymptotic_ricci_four hd
  intro a ha ha' b hb
  have hf := hc.approximate_lower hu (show 0 ≤ a/2 by positivity) (by linarith) hr
  obtain ⟨s,hs,hb'⟩ := (hf.and_eventually (eventually_ge_atTop (-b))).exists
  have hs' : 0 < s := by linarith
  refine ⟨-s,by linarith,fun x v => ?_⟩
  rw [neg_neg,show a/(2*s) = a/2/s by field_simp,div_mul_eq_mul_div,div_le_iff₀ hs',mul_comm _ s]
  exact hs x v

theorem Blowdown.classification_of_einstein_four (hc : Blowdown F J κ p ht P B f V)
    (h : F.KappaSolution J κ) (hd : n = 4) (hu : Tendsto T atTop atTop)
    (hr : Einstein P.metric (1/2)) :
    Classification F J :=
  hc.classification_of_lower_four h hd hu (fun x v => (hr x v v).symm.le)

theorem Blowdown.classification_of_constant_potential_four
    (hc : Blowdown F J κ p ht P B f V)
    (h : F.KappaSolution J κ) (hd : n = 4) (hu : Tendsto T atTop atTop)
    (hf : ∀ x y, f x = f y) : Classification F J := by
  apply hc.classification_of_einstein_four h hd hu
  intro x v w
  have hs := hc.shrinker.soliton x v w
  have he : (f : P.M → ℝ) = fun _ => f P.basepoint := funext (fun y => hf y P.basepoint)
  have hzero : hessFun P.metric (fun _ : P.M => (0 : ℝ)) x = 0 := by
    change hessFun P.metric (0 : P.M → ℝ) x = 0
    simpa using congrFun (hessFun_smul P.metric 0 (fun _ : P.M => (1:ℝ))) x
  have hcst : hessFun P.metric (fun _ => f P.basepoint) x = 0 := by
    simpa [hzero] using hessFun_add_const P.metric (f P.basepoint)
      (U := univ) (f := fun _ : P.M => (0:ℝ)) isOpen_univ contMDiffOn_const (mem_univ x)
  rw [he,hcst] at hs
  simpa using hs

end Backward
end AncientKRF
end
