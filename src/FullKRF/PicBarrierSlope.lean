import FullKRF.PicBarrierCone
import FullKRF.PicBarrierSmall

/-! # Zero derivative along curves for the optimum of a normal test -/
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

theorem support_compare (h : WeakPIC2 F) (ht : t < 0) (hB : Supported B)
    {d R : ℝ} (hC : 0 < C) (hε : 0 < ε) (hCd : R ≤ C*d)
    (hR : ∀ p : M, ∀ u v : TangentSpace Iₙ p × TangentSpace Iₙ p,
      sec (gₜ) u v = 0 → score (gₜ) B u v ≤ R)
    {β : SmoothBumpFunction Iₙ x} {y : M} (hy : y ∈ (extChartAt Iₙ x).source) (hyβ : β y = 1)
    {m : M} {u v : TangentSpace Iₙ m × TangentSpace Iₙ m}
    (hp : sec (gₜ) u v = 0) (hb : β m = 1)
    (hl : ∀ z, chartCost β (extChartAt Iₙ x y) z ≤ d →
      z ∈ (extChartAt Iₙ x).source ∧ (β =ᶠ[𝓝 z] 1) ∧
      ∀ p q : TangentSpace Iₙ z × TangentSpace Iₙ z, 0 ≤ score (gₜ) B p q →
      ∀ w : Eₙ, |differential (gₜ) B p q (tangentConstInChart (I := Iₙ) x w z)| ≤ ε/2 * ‖w‖) :
    let a := ‖extChartAt Iₙ x m - extChartAt Iₙ x y‖
    score (gₜ) B u v - best (gₜ) B y ≤ C*a^2 + ε*a := by
  let r := extChartAt Iₙ x y
  have hzero : chartCost β r y = 0 := by rw [chartCost_eq β hyβ]; simp [r]
  obtain ⟨w,p,q,hq,h₀,hm⟩ := cone_max F ht hB β r hC.le hε hzero
  have hk := hm m u v hp
  rw [chartCost_eq β hb,Real.sqrt_sq (norm_nonneg _)] at hk
  have hd : chartCost β r w ≤ d := by
    apply le_of_mul_le_mul_left _ hC
    linarith only [h₀, hCd, hR w p q hq,mul_nonneg hε.le (Real.sqrt_nonneg (chartCost β r w))]
  have hz := cone_zero h ht hB hC.le hε hq h₀ hm (fun z h' => hl z (h'.trans hd))
  obtain ⟨hs,hβ,_⟩ := hl w hd
  rw [hz,Real.sqrt_zero,mul_zero,mul_zero,sub_zero,sub_zero] at hk
  rw [chartCost_eq β hβ.self_of_nhds] at hz
  have he : w = y := (extChartAt Iₙ x).injOn hs hy (by simpa [sub_eq_zero,r] using hz)
  have hle := le_best ht B hq
  dsimp only
  unfold r at hk
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_sub]
  exact hk.trans (hle.trans_eq (congrArg (best (gₜ) B) he))

open Asymptotics
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

theorem support_flat (h : WeakPIC2 F) (ht : t < 0) (hS : Supported B)
    (hB : Normal (gₜ) B x) :
    (fun y => best (gₜ) B y - best (gₜ) B x) =o[𝓝 x]
      (fun y => extChartAt Iₙ x y - extChartAt Iₙ x x) := by
  rw [isLittleO_iff]
  intro ε hε
  let β := Classical.arbitrary (SmoothBumpFunction Iₙ x)
  let a := extChartAt Iₙ x
  let W := {z | z ∈ a.source ∧ (β =ᶠ[𝓝 z] 1) ∧
      ∀ u v : TangentSpace Iₙ z × TangentSpace Iₙ z, 0 ≤ score (gₜ) B u v →
      ∀ w : Eₙ, |differential (gₜ) B u v (tangentConstInChart (I := Iₙ) x w z)| ≤ ε/2/2 * ‖w‖}
  have hW : W ∈ 𝓝 x := inter_mem (extChartAt_source_mem_nhds x)
    (inter_mem (eventually_eventually_nhds.mpr β.eventuallyEq_one)
      (hB.small ht (half_pos (half_pos hε))))
  obtain ⟨d,hd,hc⟩ := LocalPairs.cost_near β hW
  obtain ⟨R,hR,hR'⟩ := upper F ht hS
  let C := (R+1)/d
  have hC : 0 < C := by unfold C; positivity
  have hCd : R ≤ C*d := by rw [show C*d = R+1 from div_mul_cancel₀ _ hd.ne']; linarith
  have ha : ContinuousAt a x := continuousAt_extChartAt x
  have hn : ContinuousAt (fun y => ‖a y - a x‖) x := (ha.sub continuousAt_const).norm
  have hk : ∀ᶠ y in 𝓝 x, C * ‖a y - a x‖ < ε/2 :=
    ((continuousAt_const.mul hn).eventually (Iio_mem_nhds (by simpa using half_pos hε)))
  obtain ⟨u,p,hu,_,he⟩ := attained F ht B x
  filter_upwards [hW,ha.eventually hc,hk] with y hy hy' hyc
  obtain ⟨v,q,hv,_,he'⟩ := attained F ht B y
  have ht' : C * ‖a y - a x‖^2 + ε/2 * ‖a y - a x‖ ≤ ε * ‖a y - a x‖ := by
    linarith [mul_le_mul_of_nonneg_right hyc.le (norm_nonneg (a y - a x))]
  have h₁ := support_compare h ht hS hC (half_pos hε) hCd hR' (mem_extChartAt_source x) β.eq_one
    hv hy.2.1.self_of_nhds hc.self_of_nhds
  have h₂ := support_compare h ht hS hC (half_pos hε) hCd hR' hy.1 hy.2.1.self_of_nhds
    hu β.eq_one hy'
  dsimp only at h₁ h₂
  rw [he'] at h₁
  rw [he,norm_sub_rev] at h₂
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [h₂.trans ht'],h₁.trans ht'⟩

theorem supported_curve (h : WeakPIC2 F) (ht : t < 0) (hS : Supported B)
    {γ : ℝ → M} (hγ : MDifferentiableAt Iᵣ Iₙ γ s)
    (hB : Normal (gₜ) B (γ s)) :
    HasDerivAt (fun r => best (gₜ) B (γ r)) 0 s := by
  let a := extChartAt Iₙ (γ s)
  have hd : DifferentiableAt ℝ (a ∘ γ) s :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_extChartAt (mem_chart_source Eₙ (γ s))).comp s hγ)
  rw [hasDerivAt_iff_isLittleO]
  simp only [smul_zero,sub_zero]
  exact ((support_flat h ht hS hB).comp_tendsto hγ.continuousAt).trans_isBigO hd.isBigO_sub

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
