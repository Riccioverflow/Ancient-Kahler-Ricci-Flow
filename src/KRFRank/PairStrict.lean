import KRFRank.PairOrthogonal

/-! # Strict sign of the reaction at a negative extremum -/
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
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I


theorem extremal_reaction (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) {c : ℝ} (hc : 0 < c)
    (hw : weight g x u v = 1) (hm : onPair J x u v (metricRm04 g x) = c)
    (hmax : ∀ y z, onPair J x y z (metricRm04 g x) ≤ c * weight g x y z ^ 2) :
    0 < onPair J x u v (curvatureQuadraticCombination g (metricRm04 g) x) := by
  have h₁ := test_orth hk hc hw hm hmax
  have h₂ := test_orth_J hk hc hw hm hmax
  have h := hk.identities x
  have bk := (complexBK_iff h).mp hb
  rw [onPair_rm] at hm
  have hbad : difference (paperRm g x) (J x) u v < 0 := by linarith only [hm,hc]
  have hu : u ≠ 0 := by
    rintro rfl
    have eq := h.bisec_smul (paperRm_smul g x) 0 v v
    rw [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at eq
    unfold difference at hbad
    linarith only [hbad,eq,bk 0 0,bk v v]
  have hv : v ≠ 0 := by
    rintro rfl
    have eq := h.bisec_smul (paperRm_smul g x) 0 u u
    rw [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul, h.b_symm 0 u] at eq
    unfold difference at hbad
    linarith only [hbad,eq,bk 0 0,bk u u]
  let a := Real.sqrt (g.inner x u u)
  let b := Real.sqrt (g.inner x v v)
  have ha : 0 < a := Real.sqrt_pos.mpr (g.pos _ u hu)
  have hb' : 0 < b := Real.sqrt_pos.mpr (g.pos _ v hv)
  let y := a⁻¹ • u
  let z := b⁻¹ • v
  have ey : a • y = u := smul_inv_smul₀ ha.ne' _
  have ez : b • z = v := smul_inv_smul₀ hb'.ne' _
  have he : Adapted g J x ![y,J x y,z,J x z] := by
    apply adapted hk
    · have he : a^2 = g.inner x u u := Real.sq_sqrt (g.pos _ u hu).le
      simp only [y,map_smul,smul_apply,smul_eq_mul,← he]
      field_simp
    · have he : b^2 = g.inner x v v := Real.sq_sqrt (g.pos _ v hv).le
      simp only [z,map_smul,smul_apply,smul_eq_mul,← he]
      field_simp
    · simp [y,z,h₁]
    · simp [y,z,h₂]
  obtain ⟨e,he'⟩ := he.basis hd
  have ho : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    rw [he']
    exact he.orth
  rw [← ey,← ez] at hbad ⊢
  have hp := h.reaction4_bound (paperRm_smul g x) bk y z ha hb' hbad.le
  have hy := pos_of_mul_pos_right ((sq_pos_of_ne_zero hbad.ne).trans_le hp)
    (by positivity)
  unfold onPair
  rw [pair_scale _ a a y y,pair_scale _ b b z z,pair_scale _ a b y z,
    pair_combination g x e ho,
    pair_combination g x e ho,pair_combination g x e ho,he']
  convert hy using 1
  ring

end AncientKRF.TwoPlanes
end
