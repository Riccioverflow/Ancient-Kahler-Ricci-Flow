import KRFRank.SectionComparison
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Preservation on a compact slice of a uniform lower bound -/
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
variable [SigmaCompactSpace M] {F : AncientFlow I M} {t a c : ℝ}


theorem section_preserved [CompactSpace M] (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hd : Module.finrank ℝ E = 4) (ha : a ≤ t) (ht : t < 0) (hc : c ≤ 1)
    (hl : ∀ z, SectionLower (F.S.metric a) J z c) :
    ∀ z, SectionLower (F.S.metric t) J z c := by
  rcases ha.eq_or_lt with h|h
  · exact h ▸ hl
  intro z
  apply lower_of_values
  rintro l ⟨u,v,hw,rfl⟩
  by_contra! hbad
  let m := testValue (F.S.metric t) J z u v + c - 1
  have hm : 0 < m := sub_pos.mpr hbad
  let ε := m / (2 * (t-a))
  have hε : 0 < ε := div_pos hm (mul_pos (by norm_num) (sub_pos.mpr h))
  let f (s : ℝ) (_ : M) := c - ε * (s-a)
  have hcap (s : ℝ) (hs : s ∈ Icc a t) (x : M) (_ : x ∈ (univ : Set M)) : f s x ≤ 1 :=
    (sub_le_self _ (mul_nonneg hε.le (sub_nonneg.mpr hs.1))).trans hc
  have hs (s : ℝ) (hs : s ∈ Icc a t) (x : M) (_ : x ∈ (univ : Set M))
      (_ : 0 < f s x) (hf : ¬ SectionLower (F.S.metric s) J x (f s x)) :
      a < s ∧ univ ∈ 𝓝 x ∧ ContMDiff I 𝓘(ℝ,ℝ) ∞ (f s) ∧
        ∃ d, HasDerivAt (fun r => f r x) d s ∧
          d < laplacian (leviCivitaConnection (F.S.metric s)) (F.S.metric s) (f s) x := by
    refine ⟨lt_of_le_of_ne hs.1 ?_,Filter.univ_mem,contMDiff_const,-ε,?_,?_⟩
    · intro he
      subst s
      exact hf (by simpa [f] using hl x)
    · simpa using (((hasDerivAt_id' s).sub_const a).const_mul ε).const_sub c
    · unfold f
      rw [laplacian_const]
      exact neg_neg_of_pos hε
  have he := section_comparison hk hd (fun _ h => difference_nonneg hk hb hi hd h.le)
    isCompact_univ ht (f := f) (by unfold f; fun_prop) hcap hs t ⟨ha,le_rfl⟩ z (mem_univ z) u v
  rw [hw,one_pow,mul_one] at he
  have hm' : ε * (2 * (t-a)) = m := div_mul_cancel₀ _ (mul_pos (by norm_num) (sub_pos.mpr h)).ne'
  unfold f at he
  unfold m at hm hm'
  linarith only [he,hm,hm']

end AncientKRF.TwoPlanes
end
