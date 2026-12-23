import FullKRF.PicPrevious
import FullKRF.PicCompact

/-! # First contact in a compact space-time region -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open Harnack.Local
open Orthogonal (WindowData)
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
variable {a : ℝ} {o : M} {W : ℝ → M → ℝ} {U : Set M} {k : ℝ → ℝ}

theorem first_zero (h : WindowData F.S a b o W U)
    (hk : Continuous k) (hp : ∀ t ∈ Icc a b, 0 < k t)
    (ho : WeakPIC1 F)
    (hb : b < 0) (fail : ∃ s ∈ Icc a b, Bad F W k U s) :
    ∃ t ∈ Icc a b, ∃ x, ∃ u v : TangentSpace Iₙ x × TangentSpace Iₙ x, 0 < W t x ∧
      mag (F.S.metric t) u = 1 ∧ mag (F.S.metric t) v = 1 ∧ bil (F.S.metric t) u u = 0 ∧
      test (F.S.metric t) (4 / W t x) (k t) u v = 0 ∧
      ∀ s ∈ Icc a t, ∀ y, 0 < W s y → Good (F.S.metric s) y (4 / W s y) (k s) := by
  obtain ⟨t,⟨ht,x,_,u,v,hu,hv,hz,hg⟩,hmin⟩ :=
    (bad_compact h hk hb).exists_isMinOn fail continuous_id.continuousOn
  have hw : 0 < W t x := by
    refine (h.nn t ht x).lt_of_ne ?_
    intro he
    rw [← he] at hg
    exact (gauge_boundary ho (ht.2.trans_lt hb).le (hp t ht) hu hv hz).not_ge hg
  have hs : ∀ s ∈ Icc a t, ∀ y, 0 < W s y → Good (F.S.metric s) y (4 / W s y) (k s) := by
    intro s hs y hy z w hz'
    by_contra! hn
    obtain ⟨r,hr,hb',hr'⟩ := previous_bad h hk hb ⟨hs.1,hs.2.trans ht.2⟩ hy hz' hn
    exact (hr'.trans_le hs.2).not_ge (hmin (show r ∈ {q | q ∈ Icc a b ∧ Bad F W k U q}
      from ⟨hr,hb'⟩))
  exact ⟨t,ht,x,u,v,hw,hu,hv,hz,(gauge_le hw hg).antisymm
    (hs t ⟨ht.1,le_rfl⟩ x hw u v hz),hs⟩

end Isotropic

end Paper
end AncientKRF
end
