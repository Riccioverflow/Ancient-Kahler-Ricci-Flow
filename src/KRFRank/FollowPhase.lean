import KRFRank.SpinPeak
import KRFRank.SpinSelect

/-! # Following any nonzero weight while controlling any other weight -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n



local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

variable [NeZero n]

theorem Weight.follow_phase (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hx : gradFun G f x = 0)
    (hv : G.inner x v v = 1) (ha : Weight G x v a)
    (hu : G.inner x u u = 1) (hw : Weight G x u b) (hσ : 0 < σ*a) :
    ∃ (y : M) (w : Tw y) (c : ℝ),
      y ∈ fixedComponent (action hk f (2*Real.pi/|a|)) x ∧ gradFun G f y = 0 ∧
      σ*f x < σ*f y ∧ G.inner y w w = 1 ∧ Weight G y w c ∧
      σ*c < σ*b ∧ |a| ≤ |c-b| ∧ Real.cos ((c-b)*(2*Real.pi/|a|)) = 1 := by
  let T := 2*Real.pi/|a|
  let A := action hk f T
  have hσ' : σ ≠ 0 := left_ne_zero_of_mul hσ.ne'
  have ha' : 0 < |a| := abs_pos.mpr (right_ne_zero_of_mul hσ.ne')
  have hi : improving G f σ x v := .inr ⟨hx,a,ha,hv,hσ⟩
  have hA : (mfderiv I₁ I₁ A x v : Eu) = (v : Eu) := by
    have hh := angle_at_period (c := a) ha' (.inr rfl)
    unfold A T
    rw [ha.linearization hk hs hx,hh.1,hh.2,one_smul,zero_smul,add_zero]
  have ht : (⟨x,u⟩ : TM) ∈ spinSet G J A x (b*T) :=
    ⟨hu,fixed_mem (action_fixed hk hx T),hw.linearization hk hs hx T⟩
  obtain ⟨z,d,hz,hf,hr⟩ := hi.step hk hs hb (action_isometry hk hs T) hA ht
  obtain ⟨y,e,⟨he,hy,h'⟩,hf',hr',h₀,_⟩ :=
    spin_peak hk hs hb hσ' (action_fixed hk hx T) hz
  have hR : σ * (1/2-b) < σ * ricciTensor G y e e := by
    rw [← inner_ricciSharp,hw,map_smul,smul_apply,smul_eq_mul,hu,mul_one] at hr
    exact hr.trans_le hr'
  change turns J (action hk f T) (b*T) y e at h'
  obtain ⟨c,w,h₁,h₂,h₃,h₄⟩ := h'.select hb hs h₀ he hR
  have hne : c-b ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ h₃)
  exact ⟨y,w,c,hy,h₀,hf.trans_le hf',h₁,h₂,h₃,speed_bound ha' hne h₄,h₄⟩

end Soliton
end AncientKRF
end
