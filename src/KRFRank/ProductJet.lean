import KRFRank.GradientSquareJet
import KRFRank.SupportJet
import KRFRank.ProductSupport

/-! # The jet of the Hessian product along an eigenvector at a degenerate critical point -/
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

theorem product_jet (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hb : ∀ x, BKAt g J x) (hc : ContMDiff Iᵣ I₄ ∞ γ) (hg : IsGeodesic g γ)
    (hp : gradFun g f (γ 0) = 0) (hz : hessianProduct g (γ 0) = 0)
    (hv : Weight g (γ 0) (D 0) a) {w : TangentSpace I₄ (γ 0)}
    (hw : Weight g (γ 0) w 0) (hu : g.inner (γ 0) w w = 1) :
    let Z (t : ℝ) := hessianProduct g (γ t)
    let x := γ 0
    deriv Z 0 = 0 ∧ deriv (deriv Z) 0 ≤ 4 * (2 - metricScalarAt g x) *
      (-(a * paperRm g x w (D 0) w (D 0) + a * paperRm g x (J x w) (D 0) (J x w) (D 0))) := by
  obtain ⟨U,h₀,h⟩ := line_transport hk hc w
  subst w
  let V (s : ℝ) := J (γ s) (U s)
  let L (s : ℝ) := hessFun g f (γ s) (U s) (U s)
  let d (s : ℝ) := -(metricRm04 g (γ s) (vec4 (U s) (D s) (G s) (U s)) +
    metricRm04 g (γ s) (vec4 (V s) (D s) (G s) (V s)))
  have h₁ : L 0 = 0 := by
    have ht := hs (γ 0) (U 0) (U 0)
    rw [← inner_ricciSharp,hw,map_smul,smul_apply,smul_eq_mul] at ht
    unfold L
    linarith only [ht]
  have h₂ : d 0 = 0 := by
    have hz (u : TangentSpace I₄ (γ 0)) :
        metricRm04 g (γ 0) (vec4 u (D 0) (G 0) u) = 0 :=
      (metricRm04 g (γ 0)).map_coord_zero 2 hp
    unfold d
    rw [hz,hz,add_zero,neg_zero]
  have hcZ : ContDiff ℝ ∞ (fun s => hessianProduct g (γ s)) :=
    contMDiff_iff_contDiff.mp ((product_smooth g).comp hc)
  have hcR : ContDiff ℝ ∞ (fun s => metricScalarAt g (γ s)) :=
    contMDiff_iff_contDiff.mp ((metricScalar_smooth g).comp hc)
  have hd : ∀ᶠ s in 𝓝 0, HasDerivAt L (d s) s :=
    h.mono fun _ hs' => hess_pair_deriv hk hs hc hs'.1
  have h₃ := hv.curvature_slot hk hs hc hg hp h.self_of_nhds.1
  have h₄ := hv.curvature_slot hk hs hc hg hp h.self_of_nhds.2.1
  refine support_jet (H := fun s => 4 * (2 - metricScalarAt g (γ s))) hcZ
    (contDiff_const.mul (contDiff_const.sub hcR)) hz h₁ h₂ hd (h₃.add h₄).neg ?_
  filter_upwards [h] with s h'
  exact product_support hk hs (hb _) (h'.2.2.trans hu)

end AncientKRF.Soliton
end
