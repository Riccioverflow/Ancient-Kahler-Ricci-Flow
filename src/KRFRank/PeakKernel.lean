import KRFRank.ReturnSpace

/-! # A nontrivial restricted Hessian kernel at a regular point of the fast component -/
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


theorem max_square_kernel (hs : gradientRicciSoliton G f 1)
    (hx : x ∈ fixedComponent (action hk f t) p)
    (hm : IsMaxOn (gradSq G f) (fixedComponent (action hk f t) p) x)
    (hv : v ∈ returnSpace (action hk f t) x) :
    hessFun G f x v (gradFun G f x) = 0 := by
  have h₁ := fixed_max_deriv hs hx (Newton.gradSq_smooth G f) hm hv
  rw [Newton.square_deriv hs,G.symm x (gradG G f x)] at h₁
  have h₂ : leviCivitaConnection G (gradG G f) x v = Newton.shift G x v :=
    shift_gradient hs x v
  rw [← h₂] at h₁
  rw [hessFun_eq_cov_grad G f.contMDiff]
  exact (mul_eq_zero.mp h₁).resolve_left two_ne_zero

theorem FastSlice.kernel_point (H : FastSlice h p q r) :
    let A := action h.kahler f (2*Real.pi/r)
    ∃ x ∈ fixedComponent A p, f p < f x ∧ f x < f q ∧ gradFun G f x ≠ 0 ∧
      gradFun G f x ∈ returnSpace A x ∧
      ∀ v ∈ returnSpace A x, hessFun G f x v (gradFun G f x) = 0 := by
  let A := action h.kahler f (2*Real.pi/r)
  have hp : A p = p := action_fixed h.kahler H.lower _
  have hc : IsPreconnected (fixedComponent A p) := isPreconnected_connectedComponentIn
  obtain ⟨a,ha,hb⟩ := exists_between H.gap
  obtain ⟨y,hy,he⟩ := hc.intermediate_value (fixed_mem hp) H.same f.contMDiff.continuous.continuousOn
    (show a ∈ Icc (f p) (f q) from ⟨ha.le,hb.le⟩)
  have hn : gradFun G f y ≠ 0 := by
    intro hy'
    rcases H.levels y hy hy' with h₁|h₁
    · exact ha.ne (h₁.symm.trans he)
    exact hb.ne (he.symm.trans h₁)
  obtain ⟨x,hx,hm⟩ := (fixed_compact A.continuous hp).exists_isMaxOn
    ⟨y,hy⟩ (Newton.gradSq_smooth G f).continuous.continuousOn
  have h₀ : gradFun G f x ≠ 0 := by
    have hl : 0 < gradSq G f x := (G.pos y _ hn).trans_le (hm hy)
    intro hz
    change 0 < G.inner x (gradFun G f x) (gradFun G f x) at hl
    rw [hz,map_zero] at hl
    exact (lt_irrefl (0:ℝ)) hl
  have hne : ¬IsExtrOn (f : M → ℝ) (fixedComponent A p) x := by
    have hg : RiemannianMetricComplete G := by constructor; infer_instance
    let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
    exact fun he => h₀ (fixed_extremum_any hg h.soliton hx he)
  refine ⟨x,hx,lt_of_le_of_ne (H.range x).1 ?_,lt_of_le_of_ne (H.range x).2 ?_,
    h₀,grad_return h.soliton (fixed_apply hx),fun v hv => max_square_kernel h.soliton hx hm hv⟩
  · exact fun h₁ => hne (.inl (fun y _ => h₁.symm.trans_le (H.range y).1))
  exact fun h₁ => hne (.inr (fun y _ => (H.range y).2.trans_eq h₁.symm))

end Soliton
end AncientKRF
end
