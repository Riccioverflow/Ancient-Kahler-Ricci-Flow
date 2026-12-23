import KRFRank.FixedJet
import KRFRank.FixedImages

/-! # Semidefinite second derivative on a fixed component -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E



variable {y : fixedComponent (action hk f t) p}


omit [ConnectedSpace M] [NeZero Rk] in
theorem RadialChart.fixed_minimum (he : RadialChart g y.val e)
    (hi : ∃ S ∈ 𝓝 (0:E), Set.InjOn e S)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f y.val = 0)
    {P : (fixedModel (action hk f t) y.val) →L[ℝ] (fixedModel (action hk f t) y.val)} (hid : ∀ u, P (P u) = P u) (hw : ∀ u, Weight g y.val (P u : E) 0)
    (hpos : ∀ v : (fixedModel (action hk f t) y.val), P v = 0 → v ≠ 0 → 0 < hessFun g (signed σ f) y.val (v:E) (v:E)) :
    IsLocalMin (fun z : fixedComponent (action hk f t) p => σ * f z.val) y := by
  let F := signed σ f
  let D := (fixedModel (action hk f t) y.val).subtypeL
  have hc : ∀ᶠ u in 𝓝 0, F (e (P u)) = F (e (0:(fixedModel (action hk f t) y.val))) ∧
      fderiv ℝ (fun w : (fixedModel (action hk f t) y.val) => F (e w)) (P u) = 0 := by
    have ht : Tendsto (D.comp P) (𝓝 0) (𝓝 0) :=
      by simpa using ((D.comp P).continuous.continuousAt (x := 0)).tendsto
    filter_upwards [ht.eventually he.smooth] with u hu
    have h := he.kernel_ray hk hs hp (hw u)
    change ContMDiffAt I₁ I₁ ∞ e (D (P u)) at hu
    constructor
    · change F (e (P u)) = F (e 0)
      rw [he.center]
      exact congrArg (σ * ·) h.2
    change fderiv ℝ (((F : M → ℝ) ∘ e) ∘ D) (P u) = 0
    have hd : DifferentiableAt ℝ ((F : M → ℝ) ∘ e) (D (P u)) :=
      (contMDiffAt_iff_contDiffAt.mp (F.contMDiff.contMDiffAt.comp _ hu)).differentiableAt (by simp)
    have hd' := chart_critical (g := g) (f := F) hu (by
      rw [signed_grad,show gradFun g f (e (D (P u))) = 0 from h.1,smul_zero])
    rw [fderiv_comp _ hd D.differentiableAt,hd']
    rfl
  have h := minimum_projection (he.fixed_two F (fixedModel (action hk f t) y.val)) hid hc
    (fun v hv hn => (hpos v hv hn).trans_eq (he.fixed_second _ _).symm)
  have ha : Preserves g (action hk f t) := action_isometry hk hs _
  filter_upwards [he.lift_images (y := y) ha hi _ h] with z hz
  obtain ⟨v,hv,rfl⟩ := hz
  change F y.val ≤ F (e v)
  by_contra! hn
  have hu : v = P v := hv (by change F (e v) ≤ F (e 0); rw [he.center]; exact hn.le)
  have hh : F (e (P v)) = F y.val := congrArg (σ * ·) (he.kernel_ray hk hs hp (hw v)).2
  exact hn.ne (by rw [← hu] at hh; exact hh)


end AncientKRF.Soliton
end
