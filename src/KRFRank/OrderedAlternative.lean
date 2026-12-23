import KRFRank.OrderedFixed

/-! # Restrictions on pairs of arbitrary interior levels -/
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



variable [ConnectedSpace M] {y : M} {s : ℝ}

theorem FastSlice.shared_gap (H : FastSlice h p q r) (hs : 0 < s) (hx : gradFun G f x = 0)
    (hy : y ∈ fixedComponent (action h.kahler f (2*Real.pi/s)) x) :
    (f x < f y → f x + (n+2:ℝ)*s ≤ f q) ∧
    (f y < f x → f p + (n+2:ℝ)*s ≤ f x) := by
  constructor
  · intro hl
    obtain ⟨_,_,z,_,_,_,_,_,_,_,hz⟩ :=
      h.fixed_step hs hx hy (σ := 1) (by simpa using hl)
    simpa using hz.trans (by simpa using (H.range z).2 : 1*f z ≤ f q)
  intro hl
  obtain ⟨_,_,z,_,_,_,_,_,_,_,hz⟩ :=
    h.fixed_step hs hx hy (σ := -1) (by simpa using hl)
  rw [abs_neg,abs_one,one_mul,neg_one_mul,neg_one_mul] at hz
  linarith only [hz,(H.range z).1]

theorem FastSlice.shared_two_levels (H : FastSlice h p q r) (hs : 0 < s)
    (ht : f q - f p < 2*((n+2:ℝ)*s))
    (hC : q ∈ fixedComponent (action h.kahler f (2*Real.pi/s)) p)
    (hx : gradFun G f x = 0) (hm : x ∈ fixedComponent (action h.kahler f (2*Real.pi/s)) p) :
    f x = f p ∨ f x = f q := by
  rcases (H.range x).1.eq_or_lt with hp|hp
  · exact .inl hp.symm
  rcases (H.range x).2.eq_or_lt with hq|hq
  · exact .inr hq
  have h₁ := (H.shared_gap hs hx (fixed_flip (action_fixed h.kahler H.lower _) hm)).2 hp
  have h₂ := (H.shared_gap hs hx (y := q) (by
    unfold fixedComponent
    rw [← connectedComponentIn_eq hm]
    exact hC)).1 hq
  exfalso
  linarith only [ht,h₁,h₂]

theorem FastSlice.ordered_alternative (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (hp : f p < f x) (hl : f x < f y) (hq : f y < f q) :
    (Module.finrank ℝ (weightSpace G p 0) + Module.finrank ℝ (weightSpace G x 0) +
      Module.finrank ℝ (weightSpace G y 0) + Module.finrank ℝ (weightSpace G q 0) + 6 ≤ n) ∨
    (∃ v w a b, G.inner x v v = 1 ∧ Weight G x v a ∧ G.inner x w w = 1 ∧ Weight G x w b ∧
      b < 0 ∧ -b ≤ a ∧ Real.cos (a*(2*Real.pi/|b|)) = 1) ∨
    (∃ v w a b, G.inner y v v = 1 ∧ Weight G y v a ∧ G.inner y w w = 1 ∧ Weight G y w b ∧
      0 < a ∧ a ≤ -b ∧ Real.cos (b*(2*Real.pi/|a|)) = 1) := by
  obtain ⟨_,b,_,w,_,_,hw,hw',_,hb,_,_,_,_,_,hd⟩ := H.saddle_ranks hx hp (hl.trans hq)
  obtain ⟨a,_,v,_,hv,hv',_,_,ha,_,_,_,_,_,he,_⟩ := H.saddle_ranks hy (hp.trans hl) hq
  by_cases h₁ : ReturnSign G x (2*Real.pi/|b|) (-1)
  · by_cases h₂ : ReturnSign G y (2*Real.pi/|a|) 1
    · exact .inl (h.ordered_bounds hx hy hl h₁ h₂ hb.ne ha.ne'
        (angle_at_period (abs_pos.mpr hb.ne) (.inr rfl)).1
        (angle_at_period (abs_pos.mpr ha.ne') (.inr rfl)).1 hd he)
    unfold ReturnSign at h₂
    push Not at h₂
    obtain ⟨u,c,hu,hc,hr,hc'⟩ := h₂
    rw [one_mul] at hc'
    obtain ⟨k,_,hk⟩ := unit_scale hu G
    have ht := speed_bound (abs_pos.mpr ha.ne') hc'.ne hr
    rw [abs_of_pos ha,abs_of_neg hc'] at ht
    exact .inr (.inr ⟨v,k • u,a,c,hv,hv',hk,by rw [Weight,map_smul,hc,smul_comm],ha,ht,hr⟩)
  unfold ReturnSign at h₁
  push Not at h₁
  obtain ⟨u,c,hu,hc,hr,hc'⟩ := h₁
  rw [neg_one_mul,neg_lt_zero] at hc'
  obtain ⟨k,_,hk⟩ := unit_scale hu G
  have ht := speed_bound (abs_pos.mpr hb.ne) hc'.ne' hr
  rw [abs_of_neg hb,abs_of_pos hc'] at ht
  exact .inr (.inl ⟨k • u,w,c,b,hk,by rw [Weight,map_smul,hc,smul_comm],hw,hw',hb,ht,hr⟩)



end Soliton
end AncientKRF
end
