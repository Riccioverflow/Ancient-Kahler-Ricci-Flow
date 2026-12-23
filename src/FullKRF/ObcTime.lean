import FullKRF.ObcDrift

/-! # One-sided time inequality for the two-line test -/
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
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology
variable [T2Space M] [BoundarylessManifold I M]
variable [CompleteSpace E] [SigmaCompactSpace M]
  {F : AncientFlow I M} {t : ℝ} {d l : ℝ → ℝ} {r c : ℝ}
local notation "gₜ" => F.S.metric t
local notation "Rk" => Module.finrank ℝ E

theorem inner_time (F : AncientFlow I M) (ht : t < 0) (x : M)
    (u v : TangentSpace I x) :
    HasDerivAt (fun s => (F.S.metric s).inner x u v)
      (-(2 * ricciTensor (F.S.metric t) x u v)) t := by
  have h := (F.equation t ht.le x u v).hasDerivAt (Iic_mem_nhds ht)
  rw [metricRicciAt_apply_eq_ricciTensor] at h
  refine h.congr_deriv ?_
  ring

theorem overlap_time (J : TangentJ I M) (ht : t < 0) (u v : Vx) :
    HasDerivAt (fun s => overlap (F.S.metric s) J u v)
      (-(overlapRate (gₜ) J u v)) t := by
  refine (((inner_time F ht x v u).pow 2).add
    ((inner_time F ht x v (J x u)).pow 2)).congr_deriv ?_
  simp [overlapRate]
  ring

theorem mass_time (J : TangentJ I M) (ht : t < 0) (u v : Vx) :
    HasDerivAt (fun s => mass (F.S.metric s) J u v)
      (-(massRate (gₜ) J u v)) t := by
  refine (((inner_time F ht x u u).mul (inner_time F ht x v v)).add
    (overlap_time J ht u v)).congr_deriv ?_
  unfold massRate
  ring

variable [I.Boundaryless]

theorem time_bound (hk : IsKahler (gₜ) J) (ht : t < 0)
    (hl : HasDerivAt l r t) (hd : HasDerivAt d c t)
    (hm : test (gₜ) J (l t) (d t) u v = 0)
    (hb : ∀ a b : Vx, 0 ≤ test (gₜ) J (l t) (d t) a b)
    (hp : ∀ᶠ s in 𝓝[<] t, 0 ≤ test (F.S.metric s) J (l s) (d s) u v) :
    let w := vec4 (I := I) u (J x u) v (J x v)
    2 * curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x w +
      c * mass (gₜ) J u v + r * overlap (gₜ) J u v ≤
        roughLap0SField (gₜ) (metricRm04 (gₜ)) x w := by
  let w := vec4 (I := I) u (J x u) v (J x v)
  have he : HasDerivAt (fun s => metricRm04 (F.S.metric s) x w)
      (roughLap0SField (gₜ) (metricRm04 (gₜ)) x w -
        2 * curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x w - ricciDrift (gₜ) x w) t :=
    riemann_hasDerivAt_of_solution F.S F.onPast ⟨t,ht⟩ x w
  have hx := (he.neg.add (hd.mul (mass_time (F := F) J ht u v))).add
    (hl.mul (overlap_time (F := F) J ht u v))
  have h := deriv_nonpos_of_eventually_le_left hx.differentiableAt (by
    filter_upwards [hp] with s hs
    exact hm.le.trans hs)
  rw [hx.deriv] at h
  have h' := drift_cancel hk hm hb
  dsimp only [w] at h ⊢
  linarith only [h,h']

end AncientKRF.Paper.Orthogonal
end
