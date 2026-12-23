import FullKRF.PicBarrierLocalized

/-! # A cone maximum has zero chart cost near a normal test -/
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

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
variable [NeZero n]

theorem cone_zero (h : WeakPIC2 F) (ht : t < 0) (hB : Supported B)
    (hC : 0 ≤ C) (hε : 0 < ε)
    {β : SmoothBumpFunction Iₙ x} {r : Eₙ} {y : M}
    {p q : TangentSpace Iₙ y × TangentSpace Iₙ y} (hq : sec (gₜ) p q = 0)
    (hpos : 0 ≤ score (gₜ) B p q - C * chartCost β r y - ε * Real.sqrt (chartCost β r y))
    (hm : ∀ w : M, ∀ u v : TangentSpace Iₙ w × TangentSpace Iₙ w, sec (gₜ) u v = 0 →
      score (gₜ) B u v - C * chartCost β r w - ε * Real.sqrt (chartCost β r w) ≤
      score (gₜ) B p q - C * chartCost β r y - ε * Real.sqrt (chartCost β r y))
    (hl : ∀ w, chartCost β r w ≤ chartCost β r y →
      w ∈ (extChartAt Iₙ x).source ∧ (β =ᶠ[𝓝 w] 1) ∧
      ∀ u v : TangentSpace Iₙ w × TangentSpace Iₙ w, 0 ≤ score (gₜ) B u v →
      ∀ a : Eₙ, |differential (gₜ) B u v (tangentConstInChart (I := Iₙ) x a w)| ≤ ε/2 * ‖a‖) :
    chartCost β r y = 0 := by
  by_contra hn
  let z := chartCost β r y
  have hz : 0 < z := lt_of_le_of_ne (chartCost_nonneg β r y) (Ne.symm hn)
  let D := ε/(2*Real.sqrt z) + C
  have hD : (D-C)*(2*Real.sqrt z) = ε := by
    unfold D
    rw [add_sub_cancel_right,div_mul_cancel₀ _ (by positivity)]
  let f : Fn := ⟨fun y => D*chartCost β r y,contMDiff_const.mul (chartCost_smooth β r)⟩
  have hnn : ∀ y, 0 ≤ f y := fun y =>
    mul_nonneg (add_nonneg (by positivity) hC) (chartCost_nonneg β r y)
  have hv' : 0 ≤ score (gₜ) B p q - f y := by
    change 0 ≤ score (gₜ) B p q - D*z
    change 0 ≤ score (gₜ) B p q - C*z - ε*Real.sqrt z at hpos
    have ht := congrArg (fun t => t * Real.sqrt z) hD
    rw [mul_assoc,mul_assoc (2:ℝ),Real.mul_self_sqrt hz.le] at ht
    linarith only [ht,hpos,mul_nonneg hε.le (Real.sqrt_nonneg z)]
  obtain ⟨m,U,V,hp,hh,hd⟩ := supported_contact h ht hq hB (f := f) hnn hv'
  have he : chartCost β r m = z :=
    HorizontalSet.cone_contact_radius hz (chartCost_nonneg β r m) hD hε (hm m U V hp) hh
  obtain ⟨hs,hb,hsmall⟩ := hl m he.le
  let w := extChartAt Iₙ x m - r
  have hw : ‖w‖^2 = z := (chartCost_eq β hb.self_of_nhds).symm.trans he
  have hf : HasDerivAt (fun t : ℝ => D*t) D (‖w‖^2) := by
    simpa only [mul_one] using (hasDerivAt_id' (‖w‖^2)).const_mul D
  have hd' := chartCost_radial (r := r) hs hb hf f.contMDiff
  have hv : differential (gₜ) B U V (tangentConstInChart (I := Iₙ) x w m) = D * (2*‖w‖^2) :=
    (hd _).trans hd'
  have hl' : D * (2*‖w‖^2) ≤ ε/2 * ‖w‖ := by
    rw [← hv]
    exact (le_abs_self _).trans (hsmall U V ((hv'.trans hh).trans (sub_le_self _ (hnn m))) w)
  have hsq : Real.sqrt z = ‖w‖ := by rw [← hw,Real.sqrt_sq (norm_nonneg _)]
  rw [hsq] at hD
  have hn' : 0 < ‖w‖ := hsq ▸ Real.sqrt_pos.mpr hz
  have hd'' := congrArg (fun a => a * ‖w‖) hD
  linarith [mul_pos hε hn',mul_nonneg hC (sq_nonneg ‖w‖)]


end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
