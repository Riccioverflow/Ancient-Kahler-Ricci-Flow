import KRFRank.DoubleEndpoint

/-! # Strict index increase and phase matching at one and the same endpoint -/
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
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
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

open EntropyRigidity
variable [NeZero n]


theorem StrictShrinker.index_step (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hv : G.inner x v v = 1)
    (hw : Weight G x v a) (ha : a ≠ 0)
    {e : Module.Basis (Fin Rk) ℝ (Tw x)} {c : Fin Rk → ℝ}
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hc : ∀ i, Weight G x (e i) (c i)) :
    ∃ y ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x,
      gradFun G f y = 0 ∧ a*f x < a*f y ∧
      ∀ (d : Module.Basis (Fin Rk) ℝ (Tw y)) (b : Fin Rk → ℝ),
        (∀ i j, G.inner y (d i) (d j) = if i = j then 1 else 0) →
        (∀ i, Weight G y (d i) (b i)) →
        (fixedIndex a c).card < (negativeIndex a b).card ∧
        ∃ ρ : Equiv.Perm (Fin Rk), ∀ i, a*b (ρ i) < a*c i ∧
          Real.cos ((b (ρ i)-c i)*(2*Real.pi/|a|)) = 1 := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let T := 2*Real.pi/|a|
  let A := action h.kahler f T
  have hp : A x = x := action_fixed h.kahler hx T
  have hA : v ∈ returnSpace A x := by
    have ha := angle_at_period (c := a) (abs_pos.mpr ha) (.inr rfl)
    rw [mem_returnSpace,hw.linearization h.kahler h.soliton hx]
    unfold T
    rw [ha.1,ha.2,one_smul,zero_smul,add_zero]
  have hF : PhaseFrame G J A x (fun i => c i*T) a (a • frameRic G e) 0 x e := by
    refine ⟨fixed_mem hp,fun i => (hc i).linearization h.kahler h.soliton hx T,he,?_⟩
    intro u _
    rw [map_smul,smul_eq_mul,zero_add]
  obtain ⟨u,ho,hu,hu',hu₀⟩ := fixed_source h.kahler h.soliton hx hw ha he hc
  obtain ⟨z,d',w',δ,ε,hδ,hε,hz,hD,hW⟩ :=
    hF.launch h.soliton h.positive hx hw hv (mul_self_pos.mpr ha) hA ho hu hu' hu₀
  obtain ⟨y,l,w,hl,H,W,hy⟩ := hD.common_critical hW h.soliton h.positive hp hz hε.le
  refine ⟨y,H.mem,hy,hl,fun d b hd hb => ?_⟩
  have hi := W.index h.kahler h.soliton hy (a := a)
    (by rw [mul_sub]; exact sub_pos.mpr hl) hε hd hb
  rw [Fintype.card_fin,Fintype.card_coe] at hi
  obtain ⟨ρ,hρ⟩ := H.match_all h.soliton hy he hc hd hb hδ
  exact ⟨hi,ρ,fun i => ⟨(hρ i).2,cos_of_fract (hρ i).1⟩⟩


end Soliton
end AncientKRF
end
