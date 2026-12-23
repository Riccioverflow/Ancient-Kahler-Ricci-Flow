import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

/-! # The gradient soliton equation is preserved by finite averaging of potentials -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF
namespace Paper
namespace Potential
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] {g : SmoothRiemannianMetric I X} {c : ℝ}

omit [I.Boundaryless] [T2Space X] in
theorem zero_hessian (g : SmoothRiemannianMetric I X) :
    hessFun g (fun _ => (0:ℝ)) = 0 := by
  have h := hessFun_smul g 0 (fun _ => (0:ℝ))
  rw [zero_smul,zero_smul] at h
  exact h

theorem add_hessian (g : SmoothRiemannianMetric I X) (f h : C^∞⟮I,X;ℝ⟯)
    (x : X) (v w : TangentSpace I x) :
    hessFun g (f+h : C^∞⟮I,X;ℝ⟯) x v w = hessFun g f x v w + hessFun g h x v w := by
  have hf := ((gradFun_contMDiff_total g f.contMDiff) x).mdifferentiableAt (by simp)
  have hh := ((gradFun_contMDiff_total g h.contMDiff) x).mdifferentiableAt (by simp)
  have he : gradFun g (f+h : C^∞⟮I,X;ℝ⟯) = gradFun g f + gradFun g h :=
    funext fun y => Operator.gradFun_add g
      (f.contMDiff.mdifferentiable (by simp) y) (h.contMDiff.mdifferentiable (by simp) y)
  rw [hessFun_eq_cov_grad g (f+h : C^∞⟮I,X;ℝ⟯).contMDiff,hessFun_eq_cov_grad g f.contMDiff,
    hessFun_eq_cov_grad g h.contMDiff,he]
  change g.inner x ((leviCivitaConnection g) (gradFun g f + gradFun g h) x v) w = _
  rw [(leviCivitaConnection g).isCovariantDerivativeOnUniv.add hf hh,
    add_apply,map_add,add_apply]

variable {ι : Type*}

theorem sum_hessian (g : SmoothRiemannianMetric I X) (f : ι → C^∞⟮I,X;ℝ⟯)
    (s : Finset ι) (x : X) (v w : TangentSpace I x) :
    hessFun g ((∑ i ∈ s, f i) : C^∞⟮I,X;ℝ⟯) x v w = ∑ i ∈ s, hessFun g (f i) x v w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    change hessFun g (fun _ => (0:ℝ)) x v w = _
    rw [zero_hessian]
    rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_hessian,ih]

variable [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
def mean (f : ι → C^∞⟮I,X;ℝ⟯) : C^∞⟮I,X;ℝ⟯ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i

theorem average (f : ι → C^∞⟮I,X;ℝ⟯)
    (h : ∀ i, gradientRicciSoliton g (f i) c) : gradientRicciSoliton g (mean f) c := by
  intro x v w
  let S := ∑ i, f i
  have hm : (mean f : X → ℝ) = (Fintype.card ι : ℝ)⁻¹ • (S : X → ℝ) := rfl
  rw [hm,hessFun_smul]
  change ricciTensor g x v w + (Fintype.card ι : ℝ)⁻¹ * hessFun g S x v w = _
  have he (i : ι) : hessFun g (f i) x v w = c/2*g.inner x v w - ricciTensor g x v w :=
    eq_sub_of_add_eq' (h i x v w)
  dsimp only [S]
  rw [sum_hessian]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

end Potential

end Paper
end AncientKRF
end
