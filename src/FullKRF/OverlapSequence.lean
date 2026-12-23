import FullKRF.OverlapPair
import FullKRF.TransitionTwoSided

/-! # Transitions and their inverses are asymptotically distance preserving on every bounded set -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


variable {m : ℕ} {ε : ℝ}

namespace PointedModel
variable (P : PointedModel.{u} n m κ)

abbrev distance (x y : P.X) : ℝ := (riemannianEDistOf P.H x y).toReal
abbrev ball (r : ℝ) := riemannianClosedBallOf P.H P.p r

theorem distance_lt {x y : P.X} {r : ℝ} :
    P.distance x y < r ↔ y ∈ riemannianBallOf P.H x r := by
  let : ConnectedSpace P.X := P.model.connected
  exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top P.H x y)).symm

end PointedModel

namespace Overlap.Sequence
variable (q : Sequence.{u} n m κ)

def subseq {σ : ℕ → ℕ} (h : StrictMono σ) : Sequence.{u} n m κ :=
  ⟨q.err ∘ σ,fun i => q.good (σ i),q.tends.comp h.tendsto_atTop,fun i => q.entry (σ i)⟩

def swap : Sequence.{u} n m κ :=
  ⟨q.err,q.good,q.tends,fun i => (q.entry i).swap⟩

abbrev src (i : ℕ) := (q.entry i).source
abbrev tgt (i : ℕ) := (q.entry i).target
abbrev ψ (i : ℕ) := (q.entry i).map
abbrev δ (i : ℕ) := distortion n (q.err i)

theorem limit : Tendsto q.δ atTop (𝓝 1) :=
  (distortion_tends n).comp (q.tends.mono_right nhdsWithin_le_nhds)

theorem expanding : Tendsto (fun i => (q.err i)⁻¹/512) atTop atTop := by
  simp only [div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero.comp q.tends).atTop_mul_const (by norm_num)

theorem control (r : ℝ) :
    ∀ᶠ i in atTop, (q.src i).ball r ⊆ (q.ψ i).source ∧
      ∀ x ∈ (q.src i).ball r, ∀ y ∈ (q.src i).ball r,
        (q.tgt i).distance (q.ψ i x) (q.ψ i y) ≤ q.δ i * (q.src i).distance x y ∧
        (q.src i).distance x y ≤ q.δ i * (q.tgt i).distance (q.ψ i x) (q.ψ i y) := by
  filter_upwards [q.expanding.eventually (eventually_gt_atTop r)] with i hi
  have ht : (q.src i).ball r ⊆ riemannianBallOf (q.src i).H (q.src i).p ((q.err i)⁻¹/512) :=
    fun x hx => lt_of_le_of_lt hx (ENNReal.ofReal_lt_ofReal_iff
      (by have := (q.good i).pos; positivity) |>.mpr hi)
  let p := q.entry i
  exact ⟨fun _ hx => (p.P.transition_interior p.Q (q.good i) p.overlap (ht hx)).1,
    fun _ hx _ hy => p.P.transition_two_sided p.Q (q.good i) p.overlap (ht hx) (ht hy)⟩

end Overlap.Sequence

end Paper
end AncientKRF
end
