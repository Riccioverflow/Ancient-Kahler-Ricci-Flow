import FullKRF.RealDetect

/-! # Compactly supported comparison with the scalar curvature -/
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
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

omit [BoundarylessManifold I M] in
private theorem scalar_heat_nonneg (F : AncientFlow I M) (ht : t < 0) (x : M) :
    ScalarJet F.S t x F.S.scalar (heat F.S t x F.S.scalar) ∧
    0 ≤ heat F.S t x F.S.scalar := by
  have ht' : (Iic (0:ℝ)) ∈ 𝓝 t := Iic_mem_nhds ht
  have hd := (scalar_curvature_evolution F.S F.onPast ⟨t,ht⟩ x).hasDerivAt ht'
  constructor
  · have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F.S.scalar t) := by
      have hs := scalar_joint F.S F.onPast
      have ed : ContMDiff I (𝓘(ℝ,ℝ).prod I) ∞ (fun y : M => (t,y)) :=
        (contMDiff_const (c := t)).prodMk contMDiff_id
      have q := hs.comp_contMDiff ed (fun _ => ⟨ht,mem_univ _⟩)
      exact q
    exact ⟨regular_of_smooth _ _ hs,hd.differentiableAt.hasDerivAt,rfl⟩
  · unfold heat
    rw [hd.deriv, add_sub_cancel_left]
    exact mul_nonneg (by norm_num) (normSq0S_nonneg _ _ _ _)

/-- A strict lower test in the spatial and left temporal directions. -/
def StrictTest (F : AncientFlow I M) (u : ℝ → M → ℝ) (t : ℝ) (x : M) : Prop :=
  ∃ f : ℝ → M → ℝ, f t x = u t x ∧
    (∀ᶠ y in 𝓝 x, f t y ≤ u t y) ∧ (∀ᶠ s in 𝓝[<] t, f s x ≤ u s x) ∧
    ∃ r < (0:ℝ), ScalarJet F.S t x f r

theorem no_maximum (ht : t < 0) (ha : a < t) (h : StrictTest F f t x)
    (hm : ∀ s ∈ Icc a t, ∀ y, f s y - F.S.scalar s y ≤ f t x - F.S.scalar t x) :
    False := by
  obtain ⟨g,e,hs,hp,r,hr,j⟩ := h
  obtain ⟨k,hk⟩ := scalar_heat_nonneg F ht x
  let d := f t x - F.S.scalar t x
  have J := (k.add (constant F.S x t d)).add (scale j (-1))
  have H := J.minimum (by dsimp [d]; linarith only [e]) (by
    filter_upwards [hs] with y hy
    dsimp [d]
    linarith only [hm t ⟨ha.le,le_rfl⟩ y,hy]) (by
    filter_upwards [hp,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)]
      with s hs' hst has
    dsimp [d]
    linarith only [hm s ⟨le_of_lt has,le_of_lt hst⟩ x,hs'])
  linarith only [hr,hk,H]

omit [T2Space M] [SigmaCompactSpace M] in
private theorem max_point {g : ℝ → M → ℝ}
    (K : Set M) (hc : IsCompact K)
    (hu : ∀ t ∈ Icc a b, ∀ x : M, ContinuousAt
      (fun z : ℝ × M => f z.1 z.2 - g z.1 z.2) (t,x))
    (hl : ∀ t ∈ Icc a b, ∀ x, g t x < f t x → x ∈ K)
    (hi : ∀ x, f a x ≤ g a x)
    (hs : t ∈ Icc a b) (hy : g t x < f t x) :
    ∃ s ∈ Ioc a b, ∃ y, g s y < f s y ∧
      ∀ r ∈ Icc a s, ∀ z, f r z - g r z ≤ f s y - g s y := by
  let u := fun z : ℝ × M => f z.1 z.2 - g z.1 z.2
  have hsy : (t,x) ∈ Icc a b ×ˢ K := ⟨hs,hl t hs x hy⟩
  have hh : ContinuousOn u (Icc a b ×ˢ K) := by
    rintro ⟨r,z⟩ h
    exact (hu r h.1 z).continuousWithinAt
  obtain ⟨⟨s,y⟩,⟨ht,_⟩,hm⟩ := (isCompact_Icc.prod hc).exists_isMaxOn (f := u) ⟨_,hsy⟩ hh
  have hd : 0 < f s y - g s y := (sub_pos.mpr hy).trans_le (hm hsy)
  change s ∈ Icc a b at ht
  have ha : a < s := ht.1.lt_of_ne fun h => by subst s; exact (sub_pos.mp hd).not_ge (hi _)
  refine ⟨s,⟨ha,ht.2⟩,y,sub_pos.mp hd,?_⟩
  intro r hr z
  by_cases h : g r z < f r z
  · have h' : r ∈ Icc a b := ⟨hr.1,hr.2.trans ht.2⟩
    exact hm (show (r,z) ∈ Icc a b ×ˢ K from ⟨h',hl r h' z h⟩)
  exact (sub_nonpos.mpr (le_of_not_gt h)).trans hd.le

theorem comparison (hb : b < 0) (K : Set M) (hc : IsCompact K)
    (hu : ∀ t ∈ Icc a b, ∀ x : M, ContinuousAt
      (fun z : ℝ × M => f z.1 z.2 - F.S.scalar z.1 z.2) (t,x))
    (hl : ∀ t ∈ Icc a b, ∀ x, F.S.scalar t x < f t x → x ∈ K)
    (hi : ∀ x, f a x ≤ F.S.scalar a x)
    (hj : ∀ t ∈ Ioc a b, ∀ x, F.S.scalar t x < f t x → StrictTest F f t x) :
    ∀ t ∈ Icc a b, ∀ x, f t x ≤ F.S.scalar t x := by
  by_contra! fail
  obtain ⟨s,hs,y,hy⟩ := fail
  obtain ⟨r,hr,z,hz,hm⟩ := max_point (g := F.S.scalar) K hc hu hl hi hs hy
  exact no_maximum (hr.2.trans_lt hb) hr.1 (hj r hr z hz) hm

end ScalarSpread
end AncientKRF
end
