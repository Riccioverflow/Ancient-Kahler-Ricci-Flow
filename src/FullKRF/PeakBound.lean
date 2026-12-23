import FullKRF.PeakSlice
import FullKRF.PeakControl
import FullKRF.SlabMaximum

/-! # Controlling the earlier slab by any sufficiently high late scalar value -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}
namespace FiniteKahler

theorem before_terminal [NeZero n] (hd : n = 2*m) (hκ : 0 < κ) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
      (S : SolutionFamily (I := 𝓡 n) (M := M)) (J : TangentJ (𝓡 n) M),
      FiniteKahler S J κ → ∀ t < 2, ∀ x, ∀ s ∈ Icc (1/4:ℝ) t, ∀ y,
        S.scalar s y ≤ max A (4*S.scalar t x) := by
  obtain ⟨D,hD,hb⟩ := interior_bound.{u} n κ (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨B,_,hl⟩ := slice_lower.{u} hd hκ
  obtain ⟨E,_,he⟩ := persistence.{u} n κ
  let A := max D (max B E)
  have ha : 0 < A := hD.trans_le (le_max_left _ _)
  refine ⟨A,ha,?_⟩
  intro X _ _ _ _ _ _ _ U K h r hr z u hu y
  rcases le_or_gt (U.scalar u y) A with hy|hy
  · exact hy.trans (le_max_left _ _)
  obtain ⟨s,hs,x,hx,hmax⟩ := h.near_maximum hr ha hu y hy
  have h₁ : D < U.scalar s x := (le_max_left _ _).trans_lt hx
  have h₂ : B ≤ U.scalar s x := (le_max_left _ _).trans ((le_max_right _ _).trans hx.le)
  have h₃ : E ≤ U.scalar s x := (le_max_right _ _).trans ((le_max_right _ _).trans hx.le)
  have hs' : 1/2 ≤ s := by
    by_contra! h'
    exact h₁.not_ge (hb X U K h s hs.1 (by linarith) x)
  have hp := ha.trans hx
  have hh := hl X U K h s ⟨hs',hs.2.trans hr.le⟩ x h₂
    (fun a ha => hmax a ⟨ha.1,ha.2.trans hs.2⟩) z
  have hkeep := he X U K h s r hs' hs.2 hr.le x h₃
    (fun a ha w => (hmax a ha w).trans (by linarith)) z
  exact le_max_of_le_right (by linarith [hmax u hu y])

theorem to_terminal (h : FiniteKahler S J κ) (ht : t ∈ Icc (1:ℝ) 2) (x : M)
    (hh : ∀ r < 2, ∀ u ∈ Icc (1/4:ℝ) r, ∀ y, S.scalar u y ≤ max C (4*S.scalar r x))
    (hs : s ∈ Icc (1/4:ℝ) t) (y : M) : S.scalar s y ≤ max C (4*S.scalar t x) := by
  have hc (z : M) : ContinuousOn (fun r => S.scalar r z) (Icc (0:ℝ) 2) :=
    h.solves.scalarCont.comp (f := fun r => (r,z))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,mem_univ _⟩)
  have hult : ∀ᶠ r in 𝓝[<] t, 1/4 < r ∧ r < t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds
      (show 1/4 < t by linarith [ht.1])),self_mem_nhdsWithin] with r hr hr' using ⟨hr,hr'⟩
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun r => S.scalar (min s r) y) (𝓝[<] t) (𝓝 (S.scalar s y)) := by
    have hm : Tendsto (fun r => min s r) (𝓝[<] t) (𝓝 s) := by
      simpa only [min_eq_left hs.2] using
        (tendsto_const_nhds (x := s)).min hid
    exact ((hc y s ⟨by linarith [hs.1],hs.2.trans ht.2⟩).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hm,hult.mono (fun _ hr =>
        ⟨by exact le_min (by linarith [hs.1]) (by linarith [hr.1]),
         (min_le_left _ _).trans (hs.2.trans ht.2)⟩)⟩)
  have h₂ : Tendsto (fun r => S.scalar r x) (𝓝[<] t) (𝓝 (S.scalar t x)) :=
    ((hc x t ⟨by linarith [ht.1],ht.2⟩).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hid,hult.mono (fun _ hr =>
        ⟨by linarith [hr.1],hr.2.le.trans ht.2⟩)⟩)
  apply le_of_tendsto_of_tendsto h₁ (tendsto_const_nhds.max (tendsto_const_nhds.mul h₂))
  filter_upwards [hult] with r hr
  exact hh r (hr.2.trans_le ht.2) _ ⟨le_min hs.1 hr.1.le,min_le_right _ _⟩ y

end FiniteKahler

end Paper
end AncientKRF
end
