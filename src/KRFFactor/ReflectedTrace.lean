import KRFSplitting.RicciNull
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Polarized bisectional trace in an arbitrary orthonormal frame -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}
variable [I.Boundaryless]
local notation "n" => Module.finrank ℝ E

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem orthogonal_split (g : SmoothRiemannianMetric I M)
    (x : M) (S : Submodule ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∃ a ∈ S, ∃ b : TangentSpace I x, (∀ c ∈ S, g.inner x c b = 0) ∧ v = a + b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace I x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  let : InnerProductSpace ℝ (TangentSpace I x) := Bundle.instInnerProductSpaceReal x
  obtain ⟨a,ha,b,hb,he⟩ := S.exists_add_mem_mem_orthogonal v
  exact ⟨a,ha,b,fun c hc => hb c hc,he⟩

theorem polarized_trace (hk : IsKahler g J) (x : M) (v w : TangentSpace I x)
    (e : Fin n → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, paperRm g x v (J x w) (e i) (J x (e i)) = 2 * ricciTensor g x v w := by
  have hj (i j : Fin n) :
      g.inner x (J x (e i)) (J x (e j)) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (he i j)
  have alg := hk.identities x
  have ht (u : TangentSpace I x) :
      ∑ i, bisec (paperRm g x) (J x) u (e i) = 2 * ricciTensor g x u u := by
    simp_rw [alg.b_sectional]
    rw [Finset.sum_add_distrib,sectional_trace g x u e he]
    have r := sectional_trace g x u (J x ∘ e) hj
    simp only [Function.comp_apply] at r
    rw [r,metricRicciAt_apply_eq_ricciTensor,two_mul]
  have ha := ht (v+w)
  simp only [alg.b_add,Finset.sum_add_distrib,← Finset.mul_sum,ht,map_add,add_apply,
    ricciTensor_symm g x w v] at ha
  linarith only [ha]

/-- Reflecting a frame across S cancels the cross terms in the trace. -/
theorem mixed_ricci (hk : IsKahler g J) {x : M} (hb : BKAt g J x)
    (S : Submodule ℝ (TangentSpace I x))
    (hz : ∀ v ∈ S, ∀ w, (∀ y ∈ S, g.inner x y w = 0) →
      bisec (paperRm g x) (J x) v w = 0)
    (v : TangentSpace I x) (hv : v ∈ S)
    (w : TangentSpace I x) (hw : ∀ y ∈ S, g.inner x y w = 0) :
    ricciTensor g x v w = 0 := by
  let b := smoothOrthoFrameBasis g x
  have he (i j : Fin n) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    let : NeZero n := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    simp only [b,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  choose a ha c hc hd using fun i => orthogonal_split g x S (b i)
  let r (i : Fin n) := a i - c i
  have hr (i j : Fin n) : g.inner x (r i) (r j) = if i = j then 1 else 0 := by
    rw [← he i j,hd i,hd j]
    simp only [r,map_sub,map_add,sub_apply,add_apply,hc j _ (ha i),g.symm x (c i) (a j),
      hc i _ (ha j)]
    ring
  have alg := hk.identities x
  have hp := (complexBK_iff alg).mp hb
  let Q (z : TangentSpace I x) := paperRm g x v (J x w) z (J x z)
  have hq (i : Fin n) : Q (b i) + Q (r i) = 0 := by
    have h₁ : Q (a i) = 0 := by
      unfold Q
      rw [alg.exchange w v]
      exact alg.bisec_null (paperRm_smul g x) hp
        ((alg.b_symm w (a i)).trans (hz _ (ha i) w hw)) v
    have h₂ : Q (c i) = 0 :=
      alg.bisec_null (paperRm_smul g x) hp (hz _ hv _ (hc i)) w
    rw [hd i]
    unfold Q r
    rw [alg.pair v (J x w),alg.pair v (J x w),sub_eq_add_neg,map_add,map_add,map_neg,
      alg.add,alg.add,alg.neg₁]
    simp only [alg.add₂,alg.neg₂]
    unfold Q at h₁ h₂
    rw [alg.pair] at h₁ h₂
    linarith only [h₁,h₂]
  have ht := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => hq i)
  unfold Q at ht
  rw [Finset.sum_add_distrib,polarized_trace hk x v w b he,polarized_trace hk x v w r hr] at ht
  linarith

end AncientKRF.Factor
end
