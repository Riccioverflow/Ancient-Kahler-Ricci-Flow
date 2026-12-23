import KRFRank.HeatGreen

/-! # Scalar differentiation in a prescribed gradient direction -/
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
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

structure Along (g : SmoothRiemannianMetric I M) (v : M → ℝ) (x : M)
    (w : M → ℝ) (a : ℝ) : Prop where
  smooth : Smooth w
  pair : pairing g w v x = a

namespace Along

variable {v w u : M → ℝ} {x : M} {a b : ℝ}

theorem start (g : SmoothRiemannianMetric I M) (v : M → ℝ) (x : M) (h : Smooth w) :
    Along g v x w (pairing g w v x) := ⟨h,rfl⟩

theorem const (g : SmoothRiemannianMetric I M) (v : M → ℝ) (x : M) (c : ℝ) :
    Along g v x (fun _ => c) 0 := by
  refine ⟨contMDiff_const,?_⟩
  rw [pairing,gradientFun_const,map_zero]
  rfl

theorem comp (h : Along g v x w a) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Along g v x (fun y => φ (w y)) (deriv φ (w x) * a) := by
  refine ⟨hφ.contMDiff.comp h.smooth,?_⟩
  rw [pairing,gradientFun_comp _ (hφ.differentiable (by simp) (w x))
    (h.smooth.mdifferentiable (by simp) x),map_smul,smul_apply,smul_eq_mul,← h.pair]
  rfl

theorem add (h : Along g v x w a) (hu : Along g v x u b) :
    Along g v x (fun y => w y + u y) (a+b) := by
  refine ⟨h.smooth.add hu.smooth,?_⟩
  rw [pairing,gradientFun_add _ (h.smooth.mdifferentiable (by simp) x)
    (hu.smooth.mdifferentiable (by simp) x),map_add,add_apply,← h.pair,← hu.pair]
  rfl

theorem sub (h : Along g v x w a) (hu : Along g v x u b) :
    Along g v x (fun y => w y - u y) (a-b) := by
  refine ⟨h.smooth.sub hu.smooth,?_⟩
  rw [pairing,gradientFun_sub _ (h.smooth.mdifferentiable (by simp) x)
    (hu.smooth.mdifferentiable (by simp) x),map_sub,sub_apply,← h.pair,← hu.pair]
  rfl

theorem mul (h : Along g v x w a) (hu : Along g v x u b) :
    Along g v x (fun y => w y * u y) (w x * b + u x * a) := by
  refine ⟨h.smooth.mul hu.smooth,?_⟩
  rw [pairing,gradientFun_mul _ (h.smooth.mdifferentiable (by simp) x)
    (hu.smooth.mdifferentiable (by simp) x),map_add,add_apply,map_smul,map_smul,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,← h.pair,← hu.pair]
  rfl

theorem inv (h : Along g v x w a) (hp : ∀ y, w y ≠ 0) :
    Along g v x (fun y => (w y)⁻¹) (-(w x)⁻¹ ^ 2 * a) := by
  refine ⟨h.smooth.inv₀ hp,?_⟩
  have hd : HasDerivAt (fun z : ℝ => z⁻¹) (-(w x)⁻¹ ^ 2) (w x) := by
    refine ((hasDerivAt_id' (w x)).inv (hp x)).congr_deriv ?_
    rw [neg_div,one_div,inv_pow]
  rw [pairing,gradientFun_comp _ hd.differentiableAt (h.smooth.mdifferentiable (by simp) x),
    hd.deriv,map_smul,smul_apply,smul_eq_mul,← h.pair]
  rfl

end Along
end AncientKRF.Soliton
end
