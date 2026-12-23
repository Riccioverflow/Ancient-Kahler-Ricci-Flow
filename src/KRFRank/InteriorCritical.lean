import KRFRank.InteriorTest

/-! # An interior critical value of every nonconstant fast slice -/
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

theorem FastSlice.interior_critical (H : FastSlice h p q r) :
    ∃ x, gradFun G f x = 0 ∧ f p < f x ∧ f x < f q := by
  obtain ⟨m,hm⟩ := Sphere.kahler_even h.kahler p
  have hd : n = 2*m := by omega
  obtain ⟨P,hP,hz,hy⟩ := H.interior_test hd
  by_contra hn
  apply hy.ne'
  apply h.regular_moment hd hP
  intro x hx
  apply hz
  by_cases he : f x = f p
  · exact Or.inl he
  right
  exact ((H.range x).2).eq_or_lt.resolve_right fun hl =>
    hn ⟨x,hx,lt_of_le_of_ne (H.range x).1 (Ne.symm he),hl⟩

theorem weight_toward (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (hs : σ ≠ 0) (hl : σ * f p < σ * f x) :
    ∃ (a : ℝ) (v : Tw x), G.inner x v v = 1 ∧ Weight G x v a ∧ σ*a < 0 := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hn : ¬WeightSign G x σ :=
    fun hw => hl.not_ge (hw.global_min h.kahler h.positive h.soliton hs hx p)
  unfold WeightSign at hn
  push Not at hn
  obtain ⟨v,a,hv,hw,ha⟩ := hn
  obtain ⟨b,_,hu⟩ := unit_scale hv G
  exact ⟨a,b • v,hu,by rw [Weight,map_smul,hw,smul_comm],ha⟩

theorem FastSlice.saddle (H : FastSlice h p q r) :
    ∃ (x : M) (a b : ℝ) (v u : Tw x), gradFun G f x = 0 ∧ f p < f x ∧ f x < f q ∧
      G.inner x v v = 1 ∧ Weight G x v a ∧ G.inner x u u = 1 ∧ Weight G x u b ∧
      0 < a ∧ b < 0 ∧ a-b ≤ r := by
  obtain ⟨x,hx,hp,hq⟩ := H.interior_critical
  obtain ⟨b,u,hu,hw,hb⟩ := weight_toward (p := p) h hx one_ne_zero (by simpa using hp)
  obtain ⟨a,v,hv,hv',ha⟩ := weight_toward (p := q) (σ := -1) h hx
    (by norm_num) (by simpa using hq)
  exact ⟨x,a,b,v,u,hx,hp,hq,hv,hv',hu,hw,by simpa using ha,by simpa using hb,
    H.bound.critical_width h.kahler h.soliton h.positive hx hv hv' hu hw⟩

end Soliton
end AncientKRF
end
