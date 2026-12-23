import KRFRank.PhaseMatching

/-! # A single critical destination admitting an ordered matching of the whole spectrum -/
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


theorem StrictShrinker.spectrum_step (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hv : G.inner x v v = 1)
    (hw : Weight G x v a) (hs : 0 < σ*a)
    {e : Module.Basis (Fin Rk) ℝ (Tw x)} {c : Fin Rk → ℝ}
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hc : ∀ i, Weight G x (e i) (c i)) :
    ∃ y ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x,
      gradFun G f y = 0 ∧ σ*f x < σ*f y ∧
      (∀ w ∈ returnSpace (action h.kahler f (2*Real.pi/|a|)) y, ¬improving G f σ y w) ∧
      ∀ (d : Module.Basis (Fin Rk) ℝ (Tw y)) (b : Fin Rk → ℝ),
        (∀ i j, G.inner y (d i) (d j) = if i = j then 1 else 0) →
        (∀ i, Weight G y (d i) (b i)) →
        ∃ ρ : Equiv.Perm (Fin Rk), ∀ i, σ*b (ρ i) < σ*c i ∧
          Real.cos ((b (ρ i)-c i)*(2*Real.pi/|a|)) = 1 := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let T := 2*Real.pi/|a|
  let A := action h.kahler f T
  have hp : A x = x := action_fixed h.kahler hx T
  have hA : v ∈ returnSpace A x := by
    have ha := angle_at_period (c := a) (abs_pos.mpr (right_ne_zero_of_mul hs.ne')) (.inr rfl)
    rw [mem_returnSpace,hw.linearization h.kahler h.soliton hx]
    unfold T
    rw [ha.1,ha.2,one_smul,zero_smul,add_zero]
  have hi : improving G f σ x v := .inr ⟨hx,a,hw,hv,hs⟩
  have hF : PhaseFrame G J A x (fun i => c i*T) σ (σ • frameRic G e) 0 x e := by
    refine ⟨fixed_mem hp,fun i => (hc i).linearization h.kahler h.soliton hx T,he,?_⟩
    intro u _
    rw [map_smul,smul_eq_mul,zero_add]
  obtain ⟨y,u,δ,hδ,hl,H,hy,hn⟩ := hF.endpoint h.soliton h.positive hi hA hp
    (left_ne_zero_of_mul hs.ne')
  refine ⟨y,H.mem,hy,hl,hn,fun d b hd hb => ?_⟩
  obtain ⟨ρ,hρ⟩ := H.match_all h.soliton hy he hc hd hb hδ
  exact ⟨ρ,fun i => ⟨(hρ i).2,cos_of_fract (hρ i).1⟩⟩

end Soliton
end AncientKRF
end
