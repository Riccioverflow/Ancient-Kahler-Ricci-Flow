import FullKRF.ObcRegion
import FullKRF.ObcWeight

/-! # Localized weights on complete ancient solutions without a global curvature assumption -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set Harnack Harnack.Jets Harnack.Height
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Family
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {x : M} {f k : ℝ → M → ℝ}
  {a b c t A D L : ℝ}

open DifferentialGeometry.RicciFlow
open scoped ENNReal
variable [I.Boundaryless] [T2Space M] [CompleteSpace E] [SigmaCompactSpace M]
  {F : AncientFlow I M} {o : M}

omit [I.Boundaryless] [T2Space M] [CompleteSpace E] [SigmaCompactSpace M] in
theorem choose_scale (a b A : ℝ) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧ (b-a)*(2*(4*(D*A)+12*D^2)+128*D^2) ≤ 1 := by
  have h : Continuous (fun d : ℝ => (b-a)*(2*(4*(d*A)+12*d^2)+128*d^2)) := by fun_prop
  have he := h.continuousAt (x := 0)
  have h₁ : ∀ᶠ d in 𝓝[>] (0:ℝ), (b-a)*(2*(4*(d*A)+12*d^2)+128*d^2) < 1 :=
    he.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by norm_num))
  have h₂ : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ 1 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  have h₃ : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hq,ht⟩ := (h₃.and (h₂.and h₁)).exists
  exact ⟨d,hd,hq,ht.le⟩

structure WindowData (S : SolutionFamily (I := I) (M := M)) (a b : ℝ) (o : M)
    (W : ℝ → M → ℝ) (U : Set M) : Prop where
  compact : IsCompact U
  center : W b o = b-a
  cont : ∀ t < 0, ∀ x, ContinuousAt (fun p : ℝ × M => W p.1 p.2) (t,x)
  nn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ W t x
  inside : ∀ t ∈ Icc a b, ∀ x, 0 < W t x → a < t ∧ x ∈ U
  upper : ∀ t ∈ Icc a b, ∀ x, 0 < W t x → ∃ f, Upper S W t x f

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

theorem window_exists (F : AncientFlow I M) (o : M) (a : ℝ) (hb : b < 0) :
    ∃ W U, WindowData F.S a b o W U := by
  obtain ⟨A,hA,hs⟩ := distance_support F o a hb
  obtain ⟨d,hd,hd',hl⟩ := choose_scale a b A
  obtain ⟨U,hU,hi⟩ := compact_region F o a (2/d) hb
  let R := fun s y => d * radius F.S o s y
  have hR (t) (ht : t < 0) (x : M) :
      ContinuousAt (fun p : ℝ × M => R p.1 p.2) (t,x) :=
    continuousAt_const.mul (Propagation.radius_cont F o x ht)
  have hpos (t) (ht : t ∈ Icc a b) (x : M) (hx : 0 < window R a t x) :
      a < t ∧ 0 < cutoff (R t x) := by
    have h₁ : 0 < t-a := pos_of_mul_pos_left hx (sq_nonneg _)
    refine ⟨sub_pos.mp h₁,lt_of_le_of_ne (cutoff_nn _) ?_⟩
    intro he
    simp [window,← he] at hx
  refine ⟨window R a,U,hU,?_,?_,?_,?_,?_⟩
  · have he : R b o = 0 := by simp [R,radius,riemannianEDistOf_self]
    rw [window,he,cutoff_flat zero_le_one,one_pow,mul_one]
  · intro t ht x
    exact (continuousAt_fst.sub continuousAt_const).mul
      ((cutoff_cont.continuousAt.comp (hR t ht x)).pow 2)
  · exact fun _ ht _ => mul_nonneg (sub_nonneg.mpr ht.1) (sq_nonneg _)
  · intro t ht x hx
    obtain ⟨h₁,h₂⟩ := hpos t ht x hx
    refine ⟨h₁,hi t ht x ((le_div_iff₀ hd).mpr ?_)⟩
    rw [mul_comm]
    exact (cutoff_inside h₂).le
  intro t ht x hx
  obtain ⟨h₁,h₂⟩ := hpos t ht x hx
  have hcut : ∃ f, CutLower F.S R d (d*A) t x f := by
    rcases lt_or_ge (R t x) 1 with hu|hu
    · exact ⟨_,cut_low F.S d (by positivity) hu (hR t (ht.2.trans_lt hb) x)⟩
    have he : 1 ≤ radius F.S o t x :=
      hu.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg hd')
    obtain ⟨φ,hφ⟩ := hs t ht x he
    exact ⟨_,cut_high (scale_raw hφ hd) (by positivity) hu h₂⟩
  obtain ⟨f,hf⟩ := hcut
  exact ⟨_,upper_of_cut hf (by positivity) h₁ h₂
    ((mul_le_mul_of_nonneg_right (sub_le_sub ht.2 (le_refl a)) (by positivity)).trans hl)⟩

end AncientKRF.Paper.Orthogonal
end
