import KRFRank.SeparateBalance

/-! # One period shared by all critical weights -/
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

variable [ConnectedSpace M] {d z e m : ℕ}


variable {H : FastSlice h p q r} {y : M}

def CriticalPeriod (G : SmoothRiemannianMetric I₁ M) (f : M → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ ∀ x, gradFun G f x = 0 →
    ∀ w c, w ≠ 0 → Weight G x w c → Real.cos (c*(2*Real.pi/t)) = 1

theorem StrictShrinker.full_period (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (ht : 0 < t)
    (hs : ∀ w c, w ≠ 0 → Weight G x w c → Real.cos (c*(2*Real.pi/t)) = 1) :
    CriticalPeriod G f t := by
  obtain ⟨u,k,hu,hk⟩ := weight_basis h.kahler h.positive x
  refine ⟨ht,fun y hy w c hw hc => ?_⟩
  have hm : y ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) x := by
    by_contra hd
    have hh := h.fixed_count hx hy hd hu hk
    rw [Finset.filter_true_of_mem (fun i _ => hs _ _ (u.ne_zero i) (hk i)),
      Finset.card_univ,Fintype.card_fin,finrank_euclideanSpace_fin] at hh
    omega
  obtain ⟨v,d,hv,hd⟩ := weight_basis h.kahler h.positive y
  obtain ⟨ρ,hρ⟩ := weight_matching h.soliton hx hy hm hu hk hv hd
  obtain ⟨j,rfl⟩ := hc.in_basis hw hv hd
  obtain ⟨i,rfl⟩ := ρ.surjective j
  exact (Newton.paired_phase (hρ i)).mp (hs _ _ (u.ne_zero i) (hk i))

theorem RankFourPoint.period_of_balance (S : RankFourPoint H x a b)
    (hy : gradFun G f y = 0) (ht : 0 < t)
    (h₁ : q ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y)
    (h₂ : p ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y)
    (h₃ : 2 ≤ Module.finrank ℝ (weightSpace G y t))
    (h₄ : 2 ≤ Module.finrank ℝ (weightSpace G y (-t))) :
    CriticalPeriod G f t := by
  have hm : x ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y := by
    by_contra hd
    have hh := h.fixed_pair_bound hy S.critical hd ht.ne' (neg_ne_zero.mpr ht.ne')
      (by linarith only [ht]) (angle_at_period ht (.inr (abs_of_pos ht))).1
      (angle_at_period ht (.inr (by rw [abs_neg,abs_of_pos ht]))).1
    have := S.rank
    omega
  have hq : q ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) x := by
    unfold fixedComponent
    rwa [← connectedComponentIn_eq hm]
  have hp : p ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) x := by
    unfold fixedComponent
    rwa [← connectedComponentIn_eq hm]
  obtain ⟨u,c,_,hu,hc,hc',_,hc'',_⟩ :=
    h.fixed_step ht S.critical hq (σ := 1) (by simpa using S.upper)
  obtain ⟨v,d,_,hv,hd,hd',_,hd'',_⟩ :=
    h.fixed_step ht S.critical hp (σ := -1) (by simpa using S.lower)
  have ha : c = a := by
    rcases S.spectrum _ _ (unit_nonzero hu) hc with he|he|he
    · exact he
    · linarith only [he,hc',S.neg]
    linarith only [he,hc']
  have hb : d = b := by
    rcases S.spectrum _ _ (unit_nonzero hv) hd with he|he|he
    · linarith only [he,hd',S.pos]
    · exact he
    linarith only [he,hd']
  apply h.full_period S.critical ht
  intro w e hw he
  rcases S.spectrum _ _ hw he with h₀|h₀|h₀
  · rwa [h₀,← ha]
  · rwa [h₀,← hb]
  rw [h₀,zero_mul,Real.cos_zero]


end Soliton
end AncientKRF
end
