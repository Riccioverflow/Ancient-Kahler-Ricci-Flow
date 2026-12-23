import KRFRank.SlowEnds

/-! # Two endpoint periods force a bound on the opposite saddle speed -/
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



variable [ConnectedSpace M]

omit [NeZero n] [CompactSpace M] [ConnectedSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
theorem fixed_flip {B : M → M} (hp : B p = p) (hq : q ∈ fixedComponent B p) :
    p ∈ fixedComponent B q := by
  unfold fixedComponent
  rw [← connectedComponentIn_eq hq]
  exact fixed_mem hp

theorem StrictShrinker.period_forced (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hp : gradFun G f p = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) (ht : t ≠ 0) (hne : t ≠ r)
    (hl : a * f q < a * f x)
    (hsp : ∀ w c, w ≠ 0 → Weight G x w c → c = a ∨ c = b ∨ c = 0)
    (hc : p ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x)
    (h₁ : q ∈ fixedComponent (action h.kahler f (2*Real.pi/|r|)) p)
    (h₂ : q ∈ fixedComponent (action h.kahler f (2*Real.pi/|t|)) p)
    (hd : Module.finrank ℝ (weightSpace G x b) ≤ Module.finrank ℝ (weightSpace G p r))
    (hw : ∃ w, G.inner p w w = 1 ∧ Weight G p w t) : |a| ≤ |b| := by
  let T := 2*Real.pi/|a|
  by_contra! hlt
  have ha' := (angle_at_period (c := a) (abs_pos.mpr ha) (.inr rfl)).1
  have hb' : Real.cos (b*T) ≠ 1 := fun ht => hlt.not_ge (speed_bound (abs_pos.mpr ha) hb ht)
  have hs : ReturnSign G x T a := by
    intro v c hv hv' hcos
    rcases hsp _ _ hv hv' with h₀|h₀|h₀
    · rw [h₀]; exact mul_self_nonneg _
    · exact (hb' (h₀ ▸ hcos)).elim
    rw [h₀,mul_zero]
  have hnr (s : ℝ) (hn : s ≠ 0)
      (he : q ∈ fixedComponent (action h.kahler f (2*Real.pi/|s|)) p) :
      Real.cos (s*T) ≠ 1 := by
    intro hh
    have he' : Real.cos (|s| * T) = 1 := by
      rcases le_total 0 s with h'|h'
      · rwa [abs_of_nonneg h']
      rwa [abs_of_nonpos h',neg_mul,Real.cos_neg]
    obtain ⟨k,_,hk⟩ := turn_of_positive (abs_pos.mpr ha) (abs_pos.mpr hn) he'
    apply hl.not_ge
    apply hs.bound h ha hx
    unfold fixedComponent
    rw [connectedComponentIn_eq hc,hk]
    exact fixed_multiple (action_fixed h.kahler hp _) he k
  obtain ⟨u,c,hu,hu'⟩ := weight_basis h.kahler h.positive x
  obtain ⟨v,d,hv,hv'⟩ := weight_basis h.kahler h.positive p
  obtain ⟨ρ,hρ⟩ := weight_matching h.soliton hx hp hc hu hu' hv hv'
  obtain ⟨w,hw,hw'⟩ := hw
  obtain ⟨i,hi⟩ := hw'.in_basis (unit_nonzero hw) hv hv'
  have hm := matched_single_class (d := c) (e := d) (a := b) ρ hρ
    (fun j hj => by
      rcases hsp _ _ (u.ne_zero j) (hu' j) with he|he|he
      · rw [he]; exact ha'
      · exact (hj he).elim
      rw [he,zero_mul,Real.cos_zero]) (hnr r hr h₁)
    (by rw [weight_count hu hu',weight_count hv hv']; exact hd)
  exact hnr t ht h₂ (by rw [← hi]; exact hm i (by rw [hi]; exact hne))



end Soliton
end AncientKRF
end
