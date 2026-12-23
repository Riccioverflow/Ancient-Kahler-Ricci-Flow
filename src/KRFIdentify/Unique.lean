import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-! # Uniqueness of limits from inverse distance estimates on bounded balls

The targets may carry different distance functions at each index. Two
systems of inverse charts are compared along the same bounded sequences.
One free ultrafilter works simultaneously for all points.
-/
noncomputable section
open Filter Set
open scoped Topology ENNReal
namespace AncientKRF.Identify
set_option maxHeartbeats 600000

variable {Z X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {d : ℕ → Z → Z → ℝ≥0∞} {q : ℕ → Z} {p : X} {r : Y}

def Bounded (d : ℕ → Z → Z → ℝ≥0∞) (q z : ℕ → Z) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop, d i (q i) (z i) ≤ ENNReal.ofReal R

structure Realization (d : ℕ → Z → Z → ℝ≥0∞) (q : ℕ → Z) (p : X) where
  back : ℕ → Z → X
  center : Bounded d q q
  pointed : ∀ᶠ i in atTop, back i (q i) = p
  onto : ∀ x, ∃ z, Bounded d q z ∧ ∀ᶠ i in atTop, back i (z i) = x
  compact : ∀ z, Bounded d q z → ∃ K : Set X, IsCompact K ∧ ∀ᶠ i in atTop, back i (z i) ∈ K
  control : ∀ z w, Bounded d q z → Bounded d q w → ∀ L : ℝ, 1 < L →
    ∀ᶠ i in atTop,
      edist (back i (z i)) (back i (w i)) ≤ ENNReal.ofReal L * d i (z i) (w i) ∧
      d i (z i) (w i) ≤ ENNReal.ofReal L * edist (back i (z i)) (back i (w i))

namespace Realization

local notation "𝒰" => (Ultrafilter.toFilter (hyperfilter ℕ))

def Matches (a : Realization d q p) (b : Realization d q r) (x : X) (y : Y) : Prop :=
  ∃ z, Bounded d q z ∧ Tendsto (fun i => a.back i (z i)) 𝒰 (𝓝 x) ∧
    Tendsto (fun i => b.back i (z i)) 𝒰 (𝓝 y)

variable (a : Realization d q p) (b : Realization d q r)

theorem total (x : X) : ∃ y, a.Matches b x y := by
  obtain ⟨z,hz,hx⟩ := a.onto x
  obtain ⟨K,hK,hb⟩ := b.compact z hz
  obtain ⟨y,_,hy⟩ := hK.ultrafilter_le_nhds'
    ((hyperfilter ℕ).map (fun i => b.back i (z i))) (Nat.hyperfilter_le_atTop hb)
  exact ⟨y,z,hz,tendsto_const_nhds.congr'
    (Nat.hyperfilter_le_atTop (hx.mono fun _ h => h.symm)),hy⟩

variable {a b} {x x' : X} {y y' : Y}

theorem Matches.flip (h : a.Matches b x y) : b.Matches a y x := by
  obtain ⟨z,hz,hx,hy⟩ := h
  exact ⟨z,hz,hy,hx⟩

theorem Matches.le (h : a.Matches b x y) (h' : a.Matches b x' y') :
    dist x x' ≤ dist y y' := by
  obtain ⟨z,hz,hx,hy⟩ := h
  obtain ⟨w,hw,hx',hy'⟩ := h'
  have hL (L : ℝ) (hl : 1 < L) : dist x x' ≤ L * (L * dist y y') := by
    apply le_of_tendsto_of_tendsto (hx.dist hx') ((hy.dist hy').const_mul L |>.const_mul L)
    apply Nat.hyperfilter_le_atTop
    filter_upwards [a.control z w hz hw L hl, b.control z w hz hw L hl] with i hu hv
    have hm := hu.1.trans (mul_le_mul_of_nonneg_left hv.2 (show 0 ≤ ENNReal.ofReal L from bot_le))
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _))) hm
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (zero_le_one.trans hl.le),
      ← dist_edist] using ht
  have hi : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have hm := ge_of_tendsto (hi.mul (hi.mul_const (dist y y')))
    (show ∀ᶠ L in 𝓝[>] (1:ℝ), dist x x' ≤ L * (L * dist y y') from
      eventually_mem_nhdsWithin.mono (fun L h => hL L h))
  simpa only [one_mul] using hm

theorem Matches.dist_eq (h : a.Matches b x y) (h' : a.Matches b x' y') :
    dist y y' = dist x x' := le_antisymm (h.flip.le h'.flip) (h.le h')

/-- The isometry takes the distinguished point to the distinguished point. -/
theorem unique (a : Realization d q p) (b : Realization d q r) :
    ∃ e : X ≃ᵢ Y, e p = r ∧ ∀ x, a.Matches b x (e x) := by
  choose f hf using a.total b
  have hiso : Isometry f := Isometry.of_dist_eq fun x x' => (hf x).dist_eq (hf x')
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := b.total a y
    exact ⟨x,dist_eq_zero.mp (((hf x).dist_eq hx.flip).trans (dist_self x))⟩
  have hpr : a.Matches b p r :=
    ⟨q,a.center,tendsto_const_nhds.congr'
      (Nat.hyperfilter_le_atTop (a.pointed.mono fun _ h => h.symm)),
      tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (b.pointed.mono fun _ h => h.symm))⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hiso.injective,surj⟩,hiso⟩,
    dist_eq_zero.mp (((hf p).dist_eq hpr).trans (dist_self p)),hf⟩

end Realization
end AncientKRF.Identify
end
