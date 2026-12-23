import KRFPropagation.Contact
import KRFPropagation.Front


noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Propagation
open Harnack Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000

/-- First crossing of level one, using only compact confinement
of this superlevel, without properness of the scalar itself. -/
theorem first_level {a b : ℝ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (w : ℝ → Y → ℝ) (h : ∀ s ∈ Icc a b, ∀ y, ContinuousAt
      (fun p : ℝ × Y => w p.1 p.2) (s,y))
    (hi : ∀ y, w a y < 1) {K : Set Y} (hk : IsCompact K)
    (hc : ∀ s ∈ Icc a b, ∀ y, 1 ≤ w s y → y ∈ K)
    (fail : ∃ s ∈ Icc a b, ∃ y, 1 ≤ w s y) :
    ∃ s ∈ Ioc a b, ∃ y, w s y = 1 ∧ ∀ r ∈ Icc a s, ∀ z, w r z ≤ 1 := by
  let bad := fun p : ℝ × Y => 1 ≤ w p.1 p.2
  have cp := compact_bad bad ((isCompact_Icc (a := a) (b := b)).prod hk)
    (fun p hp hn => (h p.1 hp.1 p.2).eventually
      (show ∀ᶠ u in 𝓝 (w p.1 p.2), ¬1 ≤ u from
        (gt_mem_nhds (not_le.mp hn)).mono (fun _ hv => hv.not_ge)))
  obtain ⟨s,hs,y,hy⟩ := fail
  obtain ⟨⟨t,x⟩,⟨hh,he⟩,hm⟩ := cp.exists_isMinOn
    ⟨(s,y),⟨hs,hc s hs y hy⟩,hy⟩ continuous_fst.continuousOn
  have ht : t ∈ Icc a b := hh.1
  have hl : a < t := ht.1.lt_of_ne (by rintro rfl; exact (hi x).not_ge he)
  have hb (r : ℝ) (hr : r ∈ Icc a t) (z : Y) : w r z ≤ 1 := by
    by_contra! no
    have hr₀ : r ∈ Icc a b := ⟨hr.1,hr.2.trans ht.2⟩
    have hne : a < r := hr.1.lt_of_ne (by rintro rfl; exact (hi z).not_ge no.le)
    have ct : ContinuousAt (fun u => w u z) r :=
      (h r hr₀ z).comp (f := fun u => (u,z)) (continuous_id.prodMk continuous_const).continuousAt
    have ua : ∀ᶠ u in 𝓝[<] r, a < u := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hne)
    have ur : ∀ᶠ u in 𝓝[<] r, u < r := self_mem_nhdsWithin
    have uv : ∀ᶠ u in 𝓝[<] r, 1 < w u z := ct.continuousWithinAt.eventually (lt_mem_nhds no)
    obtain ⟨u,hu,hua,hur⟩ := (uv.and (ua.and ur)).exists
    have b' : u ∈ Icc a b := ⟨hua.le,hur.le.trans hr₀.2⟩
    exact (hur.trans_le hr.2).not_ge (hm
      (show (u,z) ∈ (Icc a b ×ˢ K) ∩ {p | bad p} from ⟨⟨b',hc u b' z hu.le⟩,hu.le⟩))
  exact ⟨t,⟨hl,ht.2⟩,x,(hb t ⟨hl.le,le_rfl⟩ x).antisymm he,hb⟩

def score (R w : ℝ → M → ℝ) (s : ℝ) (y : M) := R s y * (max (w s y) 0)^2

omit [T2Space M] [TopologicalSpace M] in
theorem positive_of_cross {R w : ℝ → M → ℝ} (h : 1 ≤ score R w t x) : 0 < w t x := by
  by_contra! hn
  norm_num [score,max_eq_right hn] at h

omit [T2Space M] [TopologicalSpace M] in
theorem score_le {R w : ℝ → M → ℝ} (h : score R w t x ≤ 1) (e : f t x ≤ w t x)
    (hp : 0 < f t x) : R t x * (f t x)^2 ≤ 1 := by
  rcases le_total 0 (R t x) with hr|hr
  · apply le_trans _ h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (e.trans (le_max_left _ _)) 2) hr
  exact (mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg _)).trans zero_le_one


end Propagation
end AncientKRF
