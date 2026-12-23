import KRFStrong.End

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

namespace Harnack.Steady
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
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
open CovariantDerivative Realization
open scoped RealInnerProductSpace
open RankMP
open Minimum Ancient Strong
variable [SigmaCompactSpace M]
local notation "TV" => I.prod 𝓘(ℝ,E)

def field (hp : Positive S) (h : EternalKappaSolution S J κ) (t : ℝ) : VF I M :=
  ⟨vector S t, (hp.joint h).comp (f := fun y => (t,y))
     (contMDiff_const.prodMk contMDiff_id)⟩

theorem solve (hp : Positive S) (h : EternalKappaSolution S J κ) (t : ℝ) (W : VF I M) :
    ∃ Y : VF I M, ∀ x, ricciSharp (S.metric t) x (Y x) = W x := by
  have inv := ContMDiffOn.clm_bundle_inverse (𝕜 := ℝ) (I := I)
    (J := (𝓘(ℝ,ℝ).prod I)) (F₁ := E) (F₂ := E)
    (V₁ := TangentSpace I) (V₂ := TangentSpace I (M := M))
    (b := Prod.snd) (φ := fun p : ℝ × M => ricciSharp (S.metric p.1) p.2)
    (ricciSharp_family_contMDiffOn S h.solution) (fun p _ => hp.invertible p.1 p.2)
  change ContMDiffOn _ _ _ _ (univ ×ˢ univ) at inv
  rw [univ_prod_univ,contMDiffOn_univ] at inv
  have inw := inv.clm_bundle_apply (W.contMDiff.comp (f := Prod.snd)
    (contMDiff_snd (I := 𝓘(ℝ,ℝ)) (J := I)))
  refine ⟨⟨fun x => (ricciSharp (S.metric t) x).inverse (W x),
    inw.comp (f := fun y => (t,y)) (contMDiff_const.prodMk contMDiff_id)⟩,fun x => ?_⟩
  exact (hp.invertible t x).self_apply_inverse (W x)


end Harnack.Steady
end AncientKRF
