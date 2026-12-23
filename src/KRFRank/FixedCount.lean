import KRFRank.FixedNoPass

/-! # Frankel bound for the full list of returning weights -/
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



open Finset

variable [ConnectedSpace M]

theorem StrictShrinker.fixed_count (h : StrictShrinker G J f)
    (hp : gradFun G f p = 0) (hx : gradFun G f x = 0)
    (hdis : x ∉ fixedComponent (action h.kahler f t) p)
    {e : Module.Basis (Fin Rk) ℝ (Tw p)} {d : Fin Rk → ℝ}
    (he : ∀ i j, G.inner p (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Weight G p (e i) (d i)) :
    (Finset.univ.filter (fun i => Real.cos (d i*t) = 1)).card +
      Module.finrank ℝ (weightSpace G x 0) < n := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let A := action h.kahler f t
  have h₁ : Disjoint (fixedComponent A p) (fixedComponent A x) := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    apply hdis
    change x ∈ fixedComponent A p
    unfold fixedComponent
    rw [connectedComponentIn_eq hw,← connectedComponentIn_eq hw']
    exact fixed_mem (action_fixed h.kahler hx _)
  let S := Finset.univ.filter (fun i => Real.cos (d i*t) = 1)
  have hf : ComplexFixedFrame G J A p (Fin S.card) := by
    let ρ := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let σ (i) := (ρ.symm i).val
    have hi : Function.Injective σ := Subtype.val_injective.comp ρ.symm.injective
    refine ⟨fun i => e (σ i),fun i j => by simp only [he,hi.eq_iff],fun i => ?_⟩
    have hz : Real.cos (d (σ i)*t) = 1 := (mem_filter.mp (ρ.symm i).property).2
    have hs := Real.sin_sq_add_cos_sq (d (σ i)*t)
    rw [hz] at hs
    have hw {v : Tw p} (hv : Weight G p v (d (σ i))) :
        (mfderiv I₁ I₁ A p v : Eu) = (v:Eu) := by
      unfold A
      rw [hv.linearization h.kahler h.soliton hp,hz,show Real.sin (d (σ i)*t) = 0 by nlinarith,
        one_smul,zero_smul,add_zero]
    exact ⟨hw (hd _),hw ((hd _).rotate h.kahler)⟩
  have hi := action_isometry h.kahler h.soliton t
  have hl := fixed_dimension h.kahler h.positive hi hi (action_fixed h.kahler hp _)
    (action_fixed h.kahler hx _) hf (h.zero_frame hx t) h₁
  exact hl.trans_eq finrank_euclideanSpace_fin



end Soliton
end AncientKRF
end
