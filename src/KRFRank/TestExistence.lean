import KRFRank.ContactDerivative
import KRFRank.ContinuousContact
import KRFRank.CompactContact

/-! # Perturbation by exponential functions of a quadratic form -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {C b t r ε K m : ℝ}

def holOn (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (p : TM) : ℝ :=
  bisec (paperRm g p.proj) (J p.proj) p.2 p.2
def formOn (B : B₂) (p : TM) : ℝ := formAt B p.proj p.2 p.2

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem test_exists [CompactSpace M] (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (B : B₂) (hH : Continuous (holOn g J)) (hm : ∀ p ∈ unitVectors g, holOn g J p ≤ m)
    (hC : ∀ p ∈ unitVectors g, formOn B p ≤ C)
    {p : TM} (hp : p ∈ unitVectors g) (hp' : holOn g J p = m)
    (hb : formOn B p = b) (hK : 0 < K) :
    ∃ ε : ℝ, ∃ y : TM, TestContact g J B (x := y.proj) y.2 ε K b ∧ b ≤ formOn B y ∧
      K * (m-holOn g J y) ≤ 1 ∧ ε*slope K b (formOn B y) ≤ 1 := by
  have h₀ : 0 < boost K b C := Real.exp_pos _
  let ε := (K * boost K b C)⁻¹
  have hε : 0 < ε := inv_pos.mpr (mul_pos hK h₀)
  have hA : Continuous (formOn B) := continuous_test_form B
  let P (q : TM) := holOn g J q + ε*boost K b (formOn B q)
  have hc : Continuous P := hH.add (continuous_const.mul
    ((continuous_const.mul (hA.sub continuous_const)).rexp))
  obtain ⟨y,hy,hu⟩ := (compact_unitVectors g).exists_isMaxOn ⟨p,hp⟩ hc.continuousOn
  have ht : TestContact g J B (x := y.proj) y.2 ε K b := by
    refine ⟨hy,hε,mul_pos hK (Real.exp_pos _),?_⟩
    intro z v hv
    have hmax : P (⟨z,v⟩ : TM) ≤ P y := hu (show (⟨z,v⟩ : TM) ∈ unitVectors g from hv)
    dsimp only [P,holOn,formOn] at hmax
    exact hmax
  have hs : ε*slope K b (formOn B y) ≤ 1 := by
    unfold ε slope
    apply (inv_mul_le_iff₀ (mul_pos hK h₀)).mpr
    rw [mul_one]
    unfold boost
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hC y hy) b) hK.le)) hK.le
  refine ⟨ε,y,ht,?_,?_,hs⟩
  · have hh : P p ≤ P y := hu hp
    unfold P at hh
    rw [hp',hb] at hh
    have hle : boost K b b ≤ boost K b (formOn B y) := by
      apply le_of_mul_le_mul_left _ hε
      linarith only [hh,hm y hy]
    exact le_of_sub_nonneg (by
      unfold boost at hle
      have h := Real.exp_le_exp.mp hle
      rw [sub_self,mul_zero] at h
      exact nonneg_of_mul_nonneg_right h hK)
  have hh : P p ≤ P y := hu hp
  unfold P at hh
  rw [hp',hb] at hh
  have ht' : m - holOn g J y ≤ ε*boost K b (formOn B y) := by
    have hpos : 0 < boost K b b := Real.exp_pos _
    linarith only [hh,mul_pos hε hpos]
  unfold slope at hs
  linarith only [hs,mul_le_mul_of_nonneg_left ht' hK.le]


end AncientKRF.TwoPlanes
end
