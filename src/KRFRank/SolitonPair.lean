import KRFRank.WeightFrame
import KRFRank.DensityTime
import KRFRank.SolitonMoment

/-! # The second-order relation for the scalar and potential gradients -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.Soliton
open EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)

open TwoPlanes
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
variable {J : TangentJ I M}

def hessianProduct (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  2 - 2 * metricScalarAt g x + density g x

omit [I.Boundaryless] in
theorem hessianProduct_eq {p : M} {e : Module.Basis (Fin 4) ℝ (TangentSpace I p)}
    {a b : ℝ} (h : WeightFrame g p e a b) :
    hessianProduct g p = 8 * a * b := by
  let r (i : Fin 4) : ℝ := 1/2 - (if i.val < 2 then a else b)
  have hr (i j) : ricciTensor g p (e i) (e j) = if i = j then r i else 0 := by
    rw [← inner_ricciSharp,h.eigen i,map_smul,smul_apply,smul_eq_mul,h.orth]
    simp [r,mul_ite]
  have hn := ricci_diagonal_norm (f := e) (r := r) h.orth hr
  norm_num [Fin.sum_univ_four,r] at hn
  rw [hessianProduct,density,h.trace,normSq0S,hn]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem pairing_expand (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : M → ℝ) :
    pairing g u v x = ∑ i, g.inner x (b i) (gradientFun g u x) *
      g.inner x (b i) (gradientFun g v x) := by
  unfold pairing
  conv_lhs => arg 1; rw [← orth_coordinates b hb (gradientFun g u x)]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]

theorem scalar_gradient_pair (hs : gradientRicciSoliton g f 1)
    (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4) (x : M) (hb : BKAt g J x) :
    metricScalarAt g x * pairing g f (metricScalarAt g) x - gradSq g (metricScalarAt g) x =
      (density g x / 2) * gradSq g f x := by
  obtain ⟨e,a,b,hw⟩ := weight_frame hk hb hd
  have hp : density g x / 2 = 4 * (1/2-a) * (1/2-b) := by
    have h := hessianProduct_eq hw
    unfold hessianProduct at h
    linarith only [h,hw.trace]
  have hy (i : Fin 4) : g.inner x (e i) (gradientFun g (metricScalarAt g) x) =
      2 * (1/2 - (if i.val < 2 then a else b)) * g.inner x (e i) (gradientFun g f x) := by
    rw [g.symm,← differential1FormFun_apply_eq_inner_gradientFun,
      gradientRicciSoliton_differential_scalar hs,ricciTensor_symm,← inner_ricciSharp,
      hw.eigen i,map_smul,smul_apply,smul_eq_mul,mul_assoc]
    rfl
  change metricScalarAt g x * pairing g f (metricScalarAt g) x -
    pairing g (metricScalarAt g) (metricScalarAt g) x = density g x / 2 * pairing g f f x
  rw [hp,hw.trace,pairing_expand x e hw.orth,pairing_expand x e hw.orth,
    pairing_expand x e hw.orth,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hy i]
  split <;> ring

end AncientKRF.Soliton
end
