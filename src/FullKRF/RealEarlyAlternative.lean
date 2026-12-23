import FullKRF.RealEarlySlice
import FullKRF.PicTwistCommon

/-! # The remaining compact flow is strictly PIC₂ or yields a compact Einstein shrinker obstruction -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open Isotropic Isotropic.Deform Isotropic.Deform.Jacobi

namespace RealLeaf.Obstruction
variable {P : RealLeaf.{u} n} (h : P.Obstruction)
include h

theorem no_kahler_tail (hb : b < 0)
    (hk : ∀ t ≤ b, ∃ K, IsKahler (P.flow.S.metric t) K) : False := by
  let : CompactSpace P.X := h.compact
  obtain ⟨r,hr,hs⟩ := h.early_positive
  have ha : min b r < 0 := (min_le_left b r).trans_lt hb
  obtain ⟨J,hJ⟩ := FixedTwist.common ((by decide : 3 ≤ 4).trans h.dim) P.pic ha
    (fun t ht => (hs t (ht.le.trans (min_le_right b r))).1)
    (fun t ht => hk t (ht.le.trans (min_le_left b r)))
  exact h.no_early_complex ha J hJ

/-- A non-strict slice in a remaining irreducible example forces
Einstein slices at arbitrarily negative times. -/
theorem early_einstein (ht : t < 0) (hn : ¬ StrictPIC2 (P.flow.S.metric t)) (r : ℝ) :
    ∃ s < min r 0, ∃ c : ℝ, ∀ (x : P.X) (v w : TangentSpace (𝓡 n) x),
      ricciTensor (P.flow.S.metric s) x v w = c * (P.flow.S.metric s).inner x v w := by
  obtain ⟨b,hb,hs⟩ := h.early_alternative.resolve_left fun h' => hn (h' t ht)
  let q := min b r - 1
  have hqb : q < b := lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (min_le_left b r)
  have hqr : q < r := lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (min_le_right b r)
  by_contra hf
  apply h.no_kahler_tail (hqb.trans hb)
  intro s hsq
  exact (hs s (hsq.trans hqb.le)).resolve_left fun hc =>
    hf ⟨s,lt_min (hsq.trans_lt hqr) (hsq.trans_lt (hqb.trans hb)),hc⟩

theorem shrink_of_null (ht : t < 0) (hn : ¬ StrictPIC2 (P.flow.S.metric t)) :
    ∃ d ≤ n, ∃ A : CompactShrink.{u} d, A.Obstruction := by
  obtain ⟨s,hs,c,hc⟩ := h.early_einstein ht hn 0
  exact h.shrink_of_einstein (hs.trans_le (min_le_right 0 0)) hc

theorem strict_le_five (hd : n ≤ 5) (ht : t < 0) : StrictPIC2 (P.flow.S.metric t) := by
  by_contra hn
  obtain ⟨d,h₁,A,hA⟩ := h.shrink_of_null ht hn
  exact (Nat.not_succ_le_self 5) (hA.six_le.trans (h₁.trans hd))

theorem alternative :
    (∀ t < (0:ℝ), StrictPIC2 (P.flow.S.metric t)) ∨
      (∃ d ≤ n, ∃ A : CompactShrink.{u} d, A.Obstruction) := by
  by_cases hs : ∀ t < (0:ℝ), StrictPIC2 (P.flow.S.metric t)
  · exact Or.inl hs
  push Not at hs
  obtain ⟨t,ht,hn⟩ := hs
  exact Or.inr (h.shrink_of_null ht hn)

end RealLeaf.Obstruction

end Paper
end AncientKRF
end
