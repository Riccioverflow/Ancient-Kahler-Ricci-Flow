import KRFRank.ProductJet
import KRFRank.ProjectedMinimum

/-! # Converting the geodesic estimates to Hessian estimates -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {σ : ℝ}
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
local notation "D" => velocity (I := I₄) γ
local notation "G" => (fun s => gradFun g f (γ s))

def sqField (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄,M;ℝ⟯) : C^∞⟮I₄,M;ℝ⟯ :=
  ⟨fun x => f x - metricScalarAt g x, f.contMDiff.sub (metricScalar_smooth g)⟩

def negProduct (g : SmoothRiemannianMetric I₄ M) : C^∞⟮I₄,M;ℝ⟯ :=
  ⟨fun x => -hessianProduct g x,(product_smooth g).neg⟩

theorem radial_jet (g : SmoothRiemannianMetric I₄ M) (F : C^∞⟮I₄,M;ℝ⟯)
    (hc : ContMDiff Iᵣ I₄ ∞ γ) (hg : IsGeodesic g γ)
    (hp : γ 0 = p) {v : Eu} (hv : (D 0 : Eu) = v) :
    let r (t : ℝ) := F (γ t)
    deriv r 0 = g.inner p (gradFun g F p) v ∧
      deriv (deriv r) 0 = hessFun g F p v v := by
  subst p v
  have he : deriv (fun t => F (γ t)) = slopeOn g F γ :=
    funext fun t => (potential_deriv g F hc t).deriv
  dsimp only
  rw [he,(slope_deriv F hc hg 0).deriv]
  exact ⟨rfl,rfl⟩

variable {A : Eu → M} {v : Eu}

theorem RadialChart.square_jet (h : RadialChart g p A) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    (hv : Weight g p v a) :
    g.inner p (gradFun g (sqField g f) p) v = 0 ∧
    hessFun g (sqField g f) p v v = 2 * a^2 * g.inner p v v := by
  let γ (t : ℝ) := A (t • v)
  obtain ⟨hc,hg,hv'⟩ := h.geodesic v
  have h₀ : γ 0 = p := by simp [γ,h.center]
  obtain ⟨h₁,h₂⟩ := radial_jet g (sqField g f) hc hg h₀ hv'
  subst p
  have ht : velocity (I := I₄) γ 0 = v := hv'
  have hw : Weight g (γ 0) (velocity (I := I₄) γ 0) a := by rw [ht]; exact hv
  have hd := hw.grad_square_second hk hs hc hg hp
  have he : deriv (fun t => sqField g f (γ t)) =
      fun t => 2 * hessFun g f (γ t) (velocity (I := I₄) γ t) (gradFun g f (γ t)) :=
    funext fun t => (grad_square_along hs hc t).deriv
  change deriv (fun t => sqField g f (γ t)) 0 = _ at h₁
  change deriv (deriv (fun t => sqField g f (γ t))) 0 = _ at h₂
  rw [he] at h₁
  dsimp only at h₁
  rw [hp,map_zero,mul_zero] at h₁
  rw [he,hd.deriv,ht] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

theorem RadialChart.minus_jet (h : RadialChart g p A) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x)
    (hp : gradFun g f p = 0) (hz : hessianProduct g p = 0)
    (hv : Weight g p v a) {w : Eu} (hw : Weight g p w 0) (hu : g.inner p w w = 1) :
    g.inner p (gradFun g (negProduct g) p) v = 0 ∧
    4 * (2 - metricScalarAt g p) *
      (a * paperRm g p w v w v + a * paperRm g p (J p w) v (J p w) v) ≤
      hessFun g (negProduct g) p v v := by
  let γ (t : ℝ) := A (t • v)
  obtain ⟨hc,hg,hv'⟩ := h.geodesic v
  have h₀ : γ 0 = p := by simp [γ,h.center]
  obtain ⟨h₁,h₂⟩ := radial_jet g (negProduct g) hc hg h₀ hv'
  subst p
  have ht : velocity (I := I₄) γ 0 = v := hv'
  have hV : Weight g (γ 0) (velocity (I := I₄) γ 0) a := by rw [ht]; exact hv
  obtain ⟨hd,he⟩ := product_jet hk hs hb hc hg hp hz hV hw hu
  let Z (t : ℝ) := hessianProduct g (γ t)
  change deriv (-Z) 0 = _ at h₁
  change deriv (deriv (-Z)) 0 = _ at h₂
  rw [show deriv (-Z) = -deriv Z from funext (fun _ => deriv.neg),deriv.neg] at h₂
  rw [deriv.neg] at h₁
  rw [ht] at he
  constructor
  · exact h₁.symm.trans (by rw [hd,neg_zero])
  rw [← h₂]
  rw [mul_neg] at he
  exact le_neg.mpr he

end AncientKRF.Soliton
end
