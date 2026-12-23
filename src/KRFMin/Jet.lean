import KRFMin.Smooth
import KRFTrace.Origin

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Minimum
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets Ancient DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

open Rigidity

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem jet (S : SolutionFamily (I := I) (M := M)) {f : ℝ → M → ℝ}
    (hf : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (t : ℝ) (x : M) : ScalarJet S t x f (heat S t x f) := by
  have hx : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun s => f s x) :=
    hf.comp (contMDiff_id.prodMk (contMDiff_const (c := x)))
  have ht : ContMDiff I 𝓘(ℝ,ℝ) ∞ (f t) :=
    hf.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  exact ⟨regular_of_smooth _ _ ht, (hx.contDiff.differentiable (by simp) t).hasDerivAt, rfl⟩

variable [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem scalar_jet (h : EternalKappaSolution S J κ) (t : ℝ) (x : M) :
    ScalarJet S t x S.scalar (heat S t x S.scalar) := by
  have q := scalar_joint S h.solution
  change ContMDiffOn _ _ _ _ (univ ×ˢ univ) at q
  rw [univ_prod_univ,contMDiffOn_univ] at q
  exact jet _ q t x

omit [BoundarylessManifold I M] in
theorem origin_term (h : EternalKappaSolution S J κ) {a t : ℝ} (ha : a < t) (x : M) :
    ScalarJet S t x (fun s y => S.scalar s y / (s-a))
      (heat S t x S.scalar / (t-a) - S.scalar t x / (t-a)^2) := by
  have hq := ((hasDerivAt_id' t).sub_const a).inv (sub_pos.mpr ha).ne'
  have j := (scalar_jet h t x).weight _ hq
  convert j using 1
  · funext s y
    simp only [div_eq_mul_inv,Pi.inv_apply,mul_comm]
  · simp only [Pi.inv_apply]
    ring

theorem Positive.least_jet (hp : Positive S) (h : EternalKappaSolution S J κ)
    (t : ℝ) (x : M) : ScalarJet S t x (least S) (heat S t x (least S)) :=
  jet _ (hp.smooth h) _ _


end Harnack.Minimum
end AncientKRF
