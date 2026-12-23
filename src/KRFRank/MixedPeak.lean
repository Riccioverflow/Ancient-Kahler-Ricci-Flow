import KRFRank.PairSupport
import KRFRank.MixedNormal

/-! # A rank-one test detects precisely the null pairs of given unit vectors -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

local notation "TP" => TangentPair I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentPair I M)} {m : ℝ}


local notation "Vx" => TangentSpace I x

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]
    [FiniteDimensional ℝ E] in
theorem projection_remainder (hu : g.inner x u u = 1) (z : Vx) :
    (g.inner x u z)^2 ≤ g.inner x z z ∧
    ((g.inner x u z)^2 = g.inner x z z → z = g.inner x u z • u) := by
  let y := z - g.inner x u z • u
  have he : g.inner x y y = g.inner x z z - (g.inner x u z)^2 := by
    simp only [y,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hu,g.symm x z u]
    ring
  by_cases hy : y = 0
  · have hz := sub_eq_zero.mp hy
    rw [hy,map_zero] at he
    exact ⟨by linarith only [he],fun _ => hz⟩
  have hh := g.pos x y hy
  exact ⟨by linarith only [he,hh],fun _ => by exfalso; linarith⟩

omit [BoundarylessManifold I M] in
theorem scale_bisection (hk : IsKahler g J) (u v : Vx) (a b : ℝ) :
    bisec (paperRm g x) (J x) (a • u) (b • v) =
      a^2 * (b^2 * bisec (paperRm g x) (J x) u v) := by
  let h := hk.identities x
  rw [h.bisec_smul (paperRm_smul g x),h.b_symm u,h.bisec_smul (paperRm_smul g x),h.b_symm v]

omit [BoundarylessManifold I M] in
theorem mixed_equality (hk : IsKahler g J)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (z w : Vx)
    (hw : weight g x z w = 1) (hz : bisec (paperRm g x) (J x) z w = 0)
    (h : 1/2 ≤ g.inner x u z * g.inner x v w) :
    bisec (paperRm g x) (J x) u v = 0 := by
  obtain ⟨hz₁,hz₂⟩ := projection_remainder hu z
  obtain ⟨hw₁,hw₂⟩ := projection_remainder hv w
  have hs := sq_nonneg (g.inner x u z - g.inner x v w)
  unfold weight at hw
  have he : z = g.inner x u z • u := hz₂ (by linarith only [hs,h,hw,hw₁,hz₁])
  have hf : w = g.inner x v w • v := hw₂ (by linarith only [hs,h,hw,hw₁,hz₁])
  have hn := mul_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h))
  rw [he,hf,scale_bisection hk] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hn.1))).resolve_left
    (pow_ne_zero 2 hn.2)

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.detect (h : HorizontalPairs g (nullPairs g J)) (hk : IsKahler g J)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (hB : ∀ z w, formAt B x z w = g.inner x u z * g.inner x v w) :
    bisec (paperRm g x) (J x) u v = 0 ↔ 1/2 ≤ pairSupport (nullPairs g J) B x := by
  constructor
  · intro hz
    let a := Real.sqrt (1/2)
    have ha : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
    have hm : (⟨x,a • u,a • v⟩ : TP) ∈ nullPairs g J := by
      change weight g x (a • u) (a • v) = 1 ∧
        bisec (paperRm g x) (J x) (a • u) (a • v) = 0
      rw [weight_scale,weight,hu,hv,ha,scale_bisection hk,hz]
      norm_num
    apply le_trans _ (h.le_support B hm)
    change 1/2 ≤ formAt B x (a • u) (a • v)
    rw [hB,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hu,hv,mul_one,← pow_two,ha]
  intro hs
  obtain ⟨z,w,hw,he⟩ := h.support_attained B x
  change formAt B x z w = _ at he
  rw [← he,hB] at hs
  exact mixed_equality hk hu hv z w hw.1 hw.2 hs


end AncientKRF.TwoPlanes
end
