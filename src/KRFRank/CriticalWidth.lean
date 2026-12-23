import KRFRank.FollowPhase

/-! # Sharp spectral width at any critical point -/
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

variable [NeZero n] {y : M}

theorem WeightBound.critical_width (hm : WeightBound G r)
    (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hx : gradFun G f x = 0)
    (hv : G.inner x v v = 1) (ha : Weight G x v a)
    (hu : G.inner x u u = 1) (hw : Weight G x u b) : a-b ≤ r := by
  by_cases h : 0 < a
  · obtain ⟨z,w,c,_,_,_,h₁,h₂,h₃,h₄,_⟩ :=
      ha.follow_phase hk hs hb hx hv hu hw (σ := 1) (by simpa using h)
    rw [one_mul,one_mul] at h₃
    rw [abs_of_pos h,abs_of_neg (sub_neg.mpr h₃)] at h₄
    have hl := (abs_le.mp (hm z w c (unit_nonzero h₁) h₂)).1
    linarith only [hl,h₄]
  have hl := (abs_le.mp (hm x u b (unit_nonzero hu) hw)).1
  linarith only [hl,not_lt.mp h]

variable [SigmaCompactSpace M] [ConnectedSpace M]

theorem WeightBound.saturated (hm : WeightBound G r)
    (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hx : gradFun G f x = 0)
    (hv : G.inner x v v = 1) (ha : Weight G x v a)
    (hu : G.inner x u u = 1) (hw : Weight G x u b)
    (hpos : 0 < a) (hneg : b < 0) (he : a-b = r) :
    ∃ p q : M, p ∈ fixedComponent (action hk f (2*Real.pi/|b|)) x ∧
      q ∈ fixedComponent (action hk f (2*Real.pi/|a|)) x ∧
      gradFun G f p = 0 ∧ gradFun G f q = 0 ∧ f p < f x ∧ f x < f q ∧
      (∀ y, f p ≤ f y ∧ f y ≤ f q) ∧
      (∃ w, G.inner p w w = 1 ∧ Weight G p w r) ∧
      ∃ w, G.inner q w w = 1 ∧ Weight G q w (-r) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨q,s,c,hq,hq',h₁,hs₁,hs₂,h₃,h₄,_⟩ :=
    ha.follow_phase hk hs hb hx hv hu hw (σ := 1) (by simpa using hpos)
  obtain ⟨p,w,d,hp,hp',h₂,hw₁,hw₂,h₅,h₆,_⟩ :=
    hw.follow_phase hk hs hb hx hu hv ha (σ := -1) (by simpa using hneg)
  simp only [one_mul,neg_one_mul,neg_lt_neg_iff] at h₁ h₂ h₃ h₅
  rw [abs_of_pos hpos,abs_of_neg (sub_neg.mpr h₃)] at h₄
  rw [abs_of_neg hneg,abs_of_pos (sub_pos.mpr h₅)] at h₆
  have hc := (abs_le.mp (hm q s c (unit_nonzero hs₁) hs₂)).1
  have hd := (abs_le.mp (hm p w d (unit_nonzero hw₁) hw₂)).2
  rw [show c = -r by linarith only [h₄,hc,he]] at hs₂
  rw [show d = r by linarith only [h₆,hd,he]] at hw₂
  exact ⟨p,q,hp,hq,hp',hq',h₂,h₁,
    fun y => ⟨hm.bottom hk hb hs hw₁ hw₂ y,hm.top hk hb hs hs₁ hs₂ y⟩,
    ⟨w,hw₁,hw₂⟩,s,hs₁,hs₂⟩

end Soliton
end AncientKRF
end
