import KRFJets.Energy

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

namespace Harnack.Jets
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

open Filter
open scoped Topology

structure Regular (g : SmoothRiemannianMetric I M) (x : M) (f : M → ℝ) : Prop where
  first : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ,ℝ) f y
  grad : MDiffAt (T% fun y => gradientFun g f y) x

variable {f k : M → ℝ} {x : M}

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem regular_of_smooth (g : SmoothRiemannianMetric I M) (x : M)
    (h : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) : Regular g x f :=
  ⟨Eventually.of_forall (fun _ => h.mdifferentiableAt (by simp)),
    (gradientFun_smooth g h).mdifferentiableAt (by simp)⟩

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem Regular.add (hf : Regular g x f) (hk : Regular g x k) :
    Regular g x (fun y => f y + k y) := by
  constructor
  · filter_upwards [hf.first,hk.first] with y h j
    exact h.add j
  · apply (mdifferentiableAt_add_section hf.grad hk.grad).congr_of_eventuallyEq
    filter_upwards [hf.first,hk.first] with y h j
    exact congrArg (TotalSpace.mk' E y) (gradientFun_add g h j)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem Regular.mul (hf : Regular g x f) (hk : Regular g x k) :
    Regular g x (fun y => f y * k y) := by
  constructor
  · filter_upwards [hf.first,hk.first] with y h j
    exact h.mul j
  · have h₁ := hf.first.self_of_nhds.smul_section hk.grad
    have h₂ := hk.first.self_of_nhds.smul_section hf.grad
    apply (mdifferentiableAt_add_section h₁ h₂).congr_of_eventuallyEq
    filter_upwards [hf.first,hk.first] with y h j
    exact congrArg (TotalSpace.mk' E y) (gradientFun_mul g h j)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem regular_value (S : SolutionFamily (I := I) (M := M)) (a t : ℝ) (x : M)
    (A B : ℝ → TF 1) : Regular (S.metric t) x (value S a A B t) := by
  apply regular_of_smooth
  let U := skewField (A t) (B t)
  have k := inner0S_product_contMDiff (S.metric t)
    (Tensor0SField.domDomCongr ∞ curvatureSlotSwap (S.rm04 t)) U U
  have p := inner0S_product_contMDiff (S.metric t) (hamiltonPField (S.metric t))
    U (A t)
  have m := inner0S_product_contMDiff (S.metric t) (hamiltonMOriginField a t (S.metric t))
    (A t) (A t)
  exact (k.add ((contMDiff_const (c := (2:ℝ))).mul p)).add m

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem regular_length (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (A : ℝ → TF 1) : Regular (S.metric t) x (lengthSq S A t) :=
  regular_of_smooth _ _ (contMDiff_inner0S _ (A t) (A t))

end Harnack.Jets
end AncientKRF
