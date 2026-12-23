import KRFRank.SectionMax
import KRFRank.SectionFour

/-! # Strictly positive sectional curvature and a uniform two-line estimate -/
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

open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology


theorem SectionLower.sectional (hk : IsKahler g J) {r : ℝ} (h : SectionLower g J x r)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (ho : g.inner x u v = 0) :
    r ≤ paperRm g x u v u v := by
  have hv' := (hk.orthogonal x v v).trans hv
  have hi : g.inner x u (J x (J x v)) = 0 := by rw [hk.square,map_neg,ho,neg_zero]
  obtain ⟨h₁,h₂⟩ := opposite_orth hk (hu.trans hv'.symm) hi
  have hw : weight g x (u+J x v) (u-J x v) = 4 := by
    simp only [weight,map_add,map_sub,add_apply,sub_apply,hu,hv']
    ring
  have hl := h (u+J x v) (u-J x v)
  rw [testValue,onPair_rm,(hk.identities x).difference_section,hw,overlap,h₁,h₂] at hl
  linarith only [hl]

theorem product_of_value_one (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z)
    (hr : NullReaction g J x) (hw : weight g x u v = 1)
    (h : 1 ≤ testValue g J x u v) :
    ∃ e, ProductAt g J x e := by
  rw [testValue,onPair_rm,overlap,hw] at h
  have ho : g.inner x u v = 0 := by
    by_contra hh
    linarith only [h,hp u v,sq_pos_of_ne_zero hh,sq_nonneg (g.inner x u (J x v))]
  have hi : g.inner x u (J x v) = 0 := by
    by_contra hh
    linarith only [h,hp u v,sq_pos_of_ne_zero hh,sq_nonneg (g.inner x u v)]
  refine product_of_weighted_zero hk hb hd hp hr (by rw [hw]; norm_num) ho hi ?_
  rw [ho,hi] at h
  linarith only [h,hp u v]

variable [SigmaCompactSpace M] {F : AncientFlow I M}

theorem uniform_section_lower {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    {τ : P → ℝ} {b : P → M} (hk : F.Kahler J) (hb : F.HasBK J) (hd : Module.finrank ℝ E = 4)
    (hτ : Continuous τ) (hc : Continuous b) (ht : ∀ q, τ q < 0)
    (hp : ∀ s < 0, ∀ z : M, ∀ y w, 0 ≤ difference (paperRm (F.S.metric s) z) (J z) y w)
    (hn : ∀ q, ¬ ∃ e, ProductAt (F.S.metric (τ q)) J (b q) e) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ q, SectionLower (F.S.metric (τ q)) J (b q) r := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let A := ⋃ q, sectionValues (F.S.metric (τ q)) J (b q) 0
  have hA : IsCompact A := section_range hk continuous_const hτ hc (fun q => (ht q).le)
  have hmax : ∃ c < (1:ℝ), ∀ l ∈ A, l ≤ c := by
    by_cases ha : A.Nonempty
    · obtain ⟨d,hd',hm⟩ := hA.exists_isMaxOn ha continuousOn_id
      refine ⟨d,?_,fun l hl => hm hl⟩
      obtain ⟨q,u,v,hw,he⟩ := mem_iUnion.mp hd'
      rw [add_zero] at he
      have hr : NullReaction (F.S.metric (τ q)) J (b q) := fun _ _ hw hz =>
        contact_unscaled hk (ht q) (fun s hs => hp s (hs.trans_lt (ht q))) hw hz
      exact lt_of_not_ge fun h => hn q (product_of_value_one (hk _ (ht q).le)
        (hb _ (ht q).le _) hd (hp _ (ht q) _) hr hw (he.symm ▸ h))
    exact ⟨0,zero_lt_one,fun l hl => (ha ⟨l,hl⟩).elim⟩
  obtain ⟨c,ht',hm⟩ := hmax
  refine ⟨min 1 (1-c),lt_min zero_lt_one (sub_pos.mpr ht'),min_le_left _ _,fun q => ?_⟩
  apply lower_of_values
  rintro l ⟨u,v,hw,rfl⟩
  have he := hm _ (mem_iUnion.mpr ⟨q,u,v,hw,rfl⟩)
  linarith only [he,min_le_right (1:ℝ) (1-c)]

end AncientKRF.TwoPlanes
end
