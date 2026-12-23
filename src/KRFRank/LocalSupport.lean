import KRFRank.LocalPairs
import KRFRank.MixedCone

/-! # Support values, first derivative bounds and chart penalties on a compact neighborhood -/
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

omit [BoundarylessManifold I M] [CompleteSpace E] [I.Boundaryless]

namespace LocalPairs

theorem bound (h : LocalPairs g S) (hB : SupportedForm B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ S, |mixedOn B p| ≤ R := by
  obtain ⟨K,hK,hb⟩ := hB
  have hc := h.proper K hK
  obtain ⟨R,hR⟩ := (hc.image (continuous_mixed B).abs).bddAbove
  refine ⟨max R 0,le_max_right _ _,fun p hp => ?_⟩
  by_cases hy : p.proj ∈ K
  · exact (hR (mem_image_of_mem _ ⟨hp,hy⟩)).trans (le_max_left _ _)
  rw [mixedOn,hb _ hy,abs_zero]
  exact le_max_right _ _

theorem fiber (h : LocalPairs g S) (x : M) :
    IsCompact (S ∩ {p | p.proj = x}) := h.proper {x} isCompact_singleton

theorem le_support (h : LocalPairs g S) (B : B₂) {p : TP} (hp : p ∈ S) :
    mixedOn B p ≤ pairSupport S B p.proj :=
  le_csSup (((h.fiber p.proj).image (continuous_mixed B)).bddAbove) ⟨p,⟨hp,rfl⟩,rfl⟩

theorem support_attained (h : LocalPairs g S) (B : B₂)
    (x : M) : ∃ u v : TangentSpace I x, (⟨x,u,v⟩ : TP) ∈ S ∧
      mixedOn B ⟨x,u,v⟩ = pairSupport S B x := by
  obtain ⟨u,hu⟩ := h.zero x
  obtain ⟨⟨y,v,w⟩,hy,hm⟩ := (h.fiber x).exists_isMaxOn
    ⟨⟨x,u,0⟩,hu,rfl⟩ (continuous_mixed B).continuousOn
  have he : y = x := hy.2
  subst y
  refine ⟨v,w,hy.1,le_antisymm (h.le_support B hy.1) (csSup_le ⟨_,mem_image_of_mem _ hy⟩ ?_)⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hm hq

theorem small_derivatives (h : LocalPairs g S)
    (hB : ∀ u a v : TangentSpace I x, metricNabla0S g B x (vec3 v u a) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ u a : TangentSpace I y, (⟨y,u,a⟩ : TP) ∈ S →
      ∀ w : E, |mixedFunctional g B x ⟨y,u,a⟩ w| ≤ ε * ‖w‖ := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨D,hD,he⟩ := mixedFunctional_extension g B x
  let β := Classical.arbitrary (SmoothBumpFunction I x)
  let K := tsupport (β : M → ℝ)
  let A := ((S ∩ {p | p.proj ∈ K}) ×ˢ Metric.sphere (0 : E) 1) ∩ {q : TP × E | ε ≤ |D q|}
  let pr := fun q : TP × E => q.1.proj
  have hc : IsCompact A := ((h.proper K β.hasCompactSupport).prod (isCompact_sphere (0 : E) 1)).inter_right
    (isClosed_le continuous_const hD.abs)
  have hp : Continuous pr := TangentPair.continuous_proj.comp continuous_fst
  have hn : x ∈ (pr '' A)ᶜ := by
    rintro ⟨⟨⟨y,u,a⟩,v⟩,hv,hx⟩
    change y = x at hx
    subst y
    have hh : ε ≤ |D (⟨x,u,a⟩,v)| := hv.2
    rw [he.self_of_nhds] at hh
    change ε ≤ |metricNabla0S g B x (vec3 (tangentConstInChart (I := I) x v x) u a)| at hh
    rw [hB,abs_zero] at hh
    exact hε.not_ge hh
  filter_upwards [(hc.image hp).isClosed.isOpen_compl.mem_nhds hn,he,β.tsupport_mem_nhds] with y hy hE hK
  intro u a hu v
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hh : |D (⟨y,u,a⟩,w)| < ε := by
    by_contra! hh
    exact hy ⟨(⟨y,u,a⟩,w),⟨⟨⟨hu,hK⟩,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩,hh⟩,rfl⟩
  rw [hE] at hh
  dsimp only [w] at hh
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < ‖v‖⁻¹),
    inv_mul_lt_iff₀ (norm_pos_iff.mpr hv),mul_comm] at hh
  exact hh.le


theorem cost_near (β : SmoothBumpFunction I x) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ d > (0:ℝ), ∀ᶠ r in 𝓝 (extChartAt I x x), ∀ y,
      chartCost β r y ≤ d → y ∈ W := by
  let K := tsupport (β : M → ℝ)
  have hc : IsCompact (K ∩ (interior W)ᶜ) :=
    β.hasCompactSupport.inter_right isOpen_interior.isClosed_compl
  have hh : ∀ᶠ q : ℝ × E in 𝓝 (0, extChartAt I x x), ∀ y ∈ K ∩ (interior W)ᶜ,
      q.1 < chartCost β q.2 y := by
    apply hc.eventually_forall_of_forall_eventually
    intro y hy
    have hp := chartCost_pos β (y := y)
      (by rintro rfl; exact hy.2 (mem_interior_iff_mem_nhds.mpr hW))
    exact (continuousAt_fst.fst.eventually_lt
      ((chartCost_continuous β).comp (continuous_fst.snd.prodMk continuous_snd)).continuousAt hp)
  rw [nhds_prod_eq] at hh
  have hpos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd'⟩ := (hpos.and (hh.curry.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨min d (1/2),lt_min hd (by norm_num),?_⟩
  filter_upwards [hd'] with r hr
  intro y hy
  by_contra hn
  have hk : y ∈ K := by
    apply subset_closure
    change β y ≠ 0
    intro he
    have h₁ := hy.trans (min_le_right _ _)
    rw [chartCost,he,sub_zero,one_pow] at h₁
    linarith only [h₁,sq_nonneg ‖(0:ℝ) • extChartAt I x y - r‖]
  exact (hr y ⟨hk,fun hi => hn (interior_subset hi)⟩).not_ge (hy.trans (min_le_left _ _))

end LocalPairs

end AncientKRF.TwoPlanes
end
