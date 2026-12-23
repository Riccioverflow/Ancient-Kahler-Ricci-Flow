import FullKRF.PicNullAlgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra

/-! # The Lie algebra orthogonal to real null planes and its properness -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
local notation "Rₓ" => CurvatureTrace.operator G x
variable {A B : Module.End ℝ (TangentSpace (𝓡 n) x)}
namespace Jacobi

attribute [local instance 100] LieRing.ofAssociativeRing

section
omit [SigmaCompactSpace M]

def NullAlgebra.lie (h : NullAlgebra G x) : LieSubalgebra ℝ Endₓ where
  carrier := {L | Skew (G.inner x).toBilinForm L ∧ Kills G L}
  zero_mem' := by
    constructor
    · intro z w
      simp
    · intro z w _
      simp
  add_mem' := by
    rintro C D ⟨sc,hc⟩ ⟨sd,hd⟩
    constructor
    · intro z w
      simp only [LinearMap.add_apply,map_add,sc z w,sd z w,neg_add]
    · intro z w hz
      simp only [LinearMap.add_apply,map_add,add_apply,hc z w hz,hd z w hz,
        add_zero]
  smul_mem' := by
    rintro c C ⟨sc,hc⟩
    constructor
    · intro z w
      simp only [LinearMap.smul_apply,map_smul,sc z w,smul_neg]
    · intro z w hz
      simp only [LinearMap.smul_apply,map_smul,smul_apply,hc z w hz,smul_zero]
  lie_mem' := by
    rintro C D ⟨sc,hc⟩ ⟨sd,hd⟩
    rw [LieRing.of_associative_ring_bracket]
    constructor
    · intro z w
      rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_sub,LinearMap.sub_apply,
        sc (D z) w,sd (C z) w,sd z,sc z,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_sub]
      ring
    · intro a b hz
      exact (h a b hz).bracket hc hd sc sd

theorem NullAlgebra.mem (h : NullAlgebra G x) (p q : Tx) : Rₓ p q ∈ h.lie := by
  refine ⟨skew G x p q,?_⟩
  intro a b hz
  have hh := (h a b hz).row p q
  rw [(Eternal.algebraic G x).pair_swap,paperRm,eq_inner_riem,neg_eq_zero] at hh
  rw [G.symm]
  exact hh

def rotation (G : SmoothRiemannianMetric Iₙ M) (a b : Tx) : Endₓ where
  toFun z := G.inner x a z • b - G.inner x b z • a
  map_add' z w := by simp only [map_add,add_smul]; abel
  map_smul' c z := by simp only [map_smul,smul_eq_mul,mul_smul,smul_sub,RingHom.id_apply]

omit [T2Space M] in
theorem skew_rotation (G : SmoothRiemannianMetric Iₙ M) (a b : Tx) :
    Skew (G.inner x).toBilinForm (rotation G a b) := by
  intro z w
  change G.inner x (G.inner x a z • b - G.inner x b z • a) w =
    -G.inner x z (G.inner x a w • b - G.inner x b w • a)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,G.symm x z b,G.symm x z a]
  ring

theorem NullAlgebra.proper (h : NullAlgebra G x) {a b : Tx} (hz : paperRm G x a b a b = 0)
    (hg : 0 < G.inner x a a * G.inner x b b - G.inner x a b ^ 2) :
    ∃ L : Endₓ, Skew (G.inner x).toBilinForm L ∧ L ∉ h.lie := by
  refine ⟨rotation G a b,skew_rotation G a b,fun hm => hg.ne' ?_⟩
  have he := hm.2 a b hz
  change G.inner x (G.inner x a a • b - G.inner x b a • a) b = 0 at he
  simpa only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,G.symm x b a,pow_two] using he

end

theorem noncompact_proper [ConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (ht : t < 0) : ∃ (x : M) (H : LieSubalgebra ℝ (Module.End ℝ (TangentSpace Iₙ x))),
      (∀ p q, operator (gₜ) x p q ∈ H) ∧
      (∀ L ∈ H, Skew ((gₜ).inner x).toBilinForm L) ∧
      ∃ L, Skew ((gₜ).inner x).toBilinForm L ∧ L ∉ H := by
  have hd := hn.two_le
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,a,b,hg,he⟩ := noncompact_null_row h hi hn ht
  have ha := flow_algebra h.pic ht x
  refine ⟨x,ha.lie,ha.mem,fun _ hl => hl.1,ha.proper ?_ hg⟩
  rw [paperRm,eq_inner_riem,he,map_zero,neg_zero]

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
