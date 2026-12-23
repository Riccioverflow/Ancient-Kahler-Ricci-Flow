import KRFRank.HolPolar
import KRFRank.PairBasis

/-! # The complex space form curvature tensor in the paper's sign convention -/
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

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

def complexSpaceTensor (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ)
    (x : M) (a b z w : TangentSpace I x) : ℝ :=
  c/4 * (g.inner x a z * g.inner x b w - g.inner x a w * g.inner x b z +
    g.inner x a (J x z) * g.inner x b (J x w) - g.inner x a (J x w) * g.inner x b (J x z) +
    2 * g.inner x a (J x b) * g.inner x z (J x w))

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem space_identities (hk : IsKahler g J) (c : ℝ) (x : M) :
    KahlerIdentities (complexSpaceTensor g J c x) (J x) := by
  have hf (a b : TangentSpace I x) : g.inner x (J x a) b = - g.inner x a (J x b) := by
    have h := hk.orthogonal x a (J x b)
    rw [hk.square,map_neg] at h
    linarith only [h]
  have hs (a b : TangentSpace I x) : g.inner x a (J x b) = - g.inner x b (J x a) := by
    rw [g.symm,hf]
  refine ⟨hk.square x,?_,?_,?_,?_,?_⟩
  · intro a b z u v
    simp only [complexSpaceTensor,map_add,add_apply]
    ring
  · intro a b z w
    unfold complexSpaceTensor
    rw [hs b a]
    ring
  · intro a b z w
    unfold complexSpaceTensor
    rw [g.symm x z a,g.symm x w b,g.symm x z b,g.symm x w a,
      hs z a,hs w b,hs z b,hs w a]
    ring
  · intro a b z w
    unfold complexSpaceTensor
    rw [g.symm x z a,g.symm x b a,g.symm x z b,hs z a,hs b a,hs z b]
    ring
  · intro a b z w
    unfold complexSpaceTensor
    rw [hk.orthogonal,hk.orthogonal,hk.orthogonal,hk.orthogonal,hk.orthogonal,
      hf,hf,hf,hf]
    ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem space_hol (hk : IsKahler g J) (c : ℝ) (x : M) (z : TangentSpace I x) :
    bisec (complexSpaceTensor g J c x) (J x) z z = c * g.inner x z z ^ 2 := by
  have h := hk.orthogonal x z (J x z)
  rw [hk.square,map_neg,g.symm x (J x z) z] at h
  have hz : g.inner x z (J x z) = 0 := by linarith
  simp only [bisec,complexSpaceTensor,hk.orthogonal,hk.square,map_neg,g.symm x (J x z) z,hz]
  ring

def ConstantHol (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ) : Prop :=
  ∀ y : M, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z = c

omit [BoundarylessManifold I M] in
theorem ConstantHol.curvature {c : ℝ} (h : ConstantHol g J c) (hk : IsKahler g J)
    (x : M) (a b z w : TangentSpace I x) :
    paperRm g x a b z w = complexSpaceTensor g J c x a b z w := by
  have k := hk.identities x
  refine k.ext_of_hol (space_identities hk c x) ?_ a b z w
  intro y
  have hs := k.hol_scale (paperRm_smul g x)
  rw [space_hol hk]
  by_cases hy : y = 0
  · have he := hs 0 y
    simp only [zero_smul,zero_pow (by decide : 4 ≠ 0),zero_mul] at he
    simp [hy,he]
  obtain ⟨r,hr,h₀⟩ := unit_scale hy g
  have hv := h x _ h₀
  rw [hs] at hv
  apply mul_left_cancel₀ (pow_ne_zero 4 hr.ne')
  rw [hv]
  simp only [map_smul,smul_apply,smul_eq_mul] at h₀
  calc
    c = c * (r*(r*g.inner x y y))^2 := by rw [h₀,one_pow,mul_one]
    _ = _ := by ring

end AncientKRF.TwoPlanes
end
