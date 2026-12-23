import KRFPropagation.Comparison

/-! # Comparing reduced lengths on a single normalized slice -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s δ : ℝ}


/-- The old action pays for the kinetic energy of the replacement.
The error is proportional to the fraction of time being replaced. -/
theorem action_move (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) (y : M)
    (hxy : radius F.S (γ s) (b-s^2) y ≤ δ^2*s) :
    lCost F.S b (γ 0) y (s^2) ≤
      factor K δ * lRegularizedAction F.S b γ 0 s + (1+8*K^2)*δ*s := by
  let a := s-δ*s
  have ha : s/2 ≤ a := (split_end hs hd hd').1
  have has : a < s := (split_end hs hd hd').2
  have ha0 : 0 ≤ a := (half_pos hs).le.trans ha
  have he : s-a = δ*s := sub_sub_cancel _ _
  have htri : radius F.S (γ a) (b-s^2) y ≤
      Real.exp (8*K^2*δ)*radius F.S (γ a) (b-a^2) (γ s) +
        radius F.S (γ s) (b-s^2) y := by
    refine le_trans ?_ (add_le_add (short_distortion h k hb hs ha has.le he (γ a) (γ s)) le_rfl)
    exact riemannianEDistOf_toReal_triangle (F.S.metric (b-s^2)) (γ a) (γ s) y
      (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)
  have hmove := move_energy hs has hd (by linarith only [hd']) he
    (tail_distance h hb hγ ha0 has.le) hxy ENNReal.toReal_nonneg htri ENNReal.toReal_nonneg
  have hadd := lRegularizedAction_add F.S b γ 0 a s (integrable F hb hγ 0 a)
    (integrable F hb hγ a s)
  have hcomp := replace_tail h k hb hs ha has hγ y
  have hprefix := le_mul_of_one_le_left (action_nonneg h hb γ ha0)
    (factor_ge (K := K) hd.le)
  rw [← hadd]
  change lCost F.S b (γ 0) y (s^2) ≤ lRegularizedAction F.S b γ 0 a +
    ((radius F.S (γ a) (b-s^2) y)^2/(2*(s-a)) + 8*K^2*(s-a)) at hcomp
  have herr : 8*K^2*(s-a) = 8*K^2*(δ*s) := by rw [he]
  linarith only [hmove,hcomp,hprefix,herr]

theorem cost_move (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (p x y : M) (hxy : radius F.S x (b-s^2) y ≤ δ^2*s) :
    lCost F.S b p y (s^2) ≤ factor K δ*lCost F.S b p x (s^2) + (1+8*K^2)*δ*s := by
  have hp : 0 < factor K δ := zero_lt_one.trans_le (factor_ge hd.le)
  by_contra! hbad
  have hcut : lCost F.S b p x (s^2) <
      (lCost F.S b p y (s^2)-(1+8*K^2)*δ*s)/factor K δ :=
    (lt_div_iff₀' hp).mpr (by linarith only [hbad])
  obtain ⟨γ,hγ,h0,hx,hlt⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected F.S b p x _ (sq_pos_of_pos hs) _ hcut
  rw [Real.sqrt_sq hs.le] at hx hlt
  have hq := action_move h k hb hs hd hd' hγ y (by rwa [hx])
  rw [h0] at hq
  linarith only [hq,(lt_div_iff₀' hp).mp hlt]

/-- Only the normalized distance between the endpoints enters the
hypothesis. The estimate is global and the pole may be terminal. -/
theorem length_move (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < T) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (p x y : M) (hxy : (riemannianEDistOf (slice F b ht) x y).toReal ≤ δ^2) :
    redLength F.S b p y T ≤ factor K δ*redLength F.S b p x T + (1+8*K^2)*δ/2 := by
  have hs := Real.sqrt_pos.mpr ht
  rw [slice_radius,div_le_iff₀ hs] at hxy
  have hc := cost_move h k hb hs hd hd' p x y (by rwa [Real.sq_sqrt ht.le])
  rw [Real.sq_sqrt ht.le] at hc
  rw [redLength,redLength,div_le_iff₀ (by positivity),add_mul,mul_assoc (factor K δ),
      div_mul_cancel₀ _ (by positivity)]
  linarith only [hc]

end AncientKRF.Reduced
