import KRFRank.SideCap

/-! # Uniformity of the slow weights when the two side bounds meet -/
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


theorem FastSlice.reverse_complement (H : FastSlice h p q r) {w : Tw q}
    (hu : G.inner q w w = 1) (hw : Weight G q w b) (hb : b < 0) (hbr : -r < b) :
    ∃ v : Tw p, G.inner p v v = 1 ∧ Weight G p v (b+r) := by
  obtain ⟨a,v,hv₁,hv₂,ha⟩ := hw.match_component hu h.positive h.soliton H.upper H.lower
    (fixed_flip (action_fixed h.kahler H.lower _) H.same)
  have hn := (hv₂.endpoint_signs hv₁ h.soliton h.kahler H.lower).1 (fun y => (H.range y).1)
  have hl := (abs_le.mp (H.bound p v a (unit_nonzero hv₁) hv₂)).2
  have he : |a-b| = a-b := abs_of_pos (by linarith only [hn,hb])
  have hd : |a-b| < 2*r := by rw [he]; linarith only [hl,hbr]
  rcases small_turn H.pos hd ha with e|e
  · linarith only [e,hb,hn]
  rw [he] at e
  exact ⟨v,hv₁,by rwa [show b+r = a by linarith only [e]]⟩

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem StrictShrinker.other_rank (h : StrictShrinker G J f)
    (hr : Module.finrank ℝ (weightSpace G x r) = 2) (ht : t ≠ r)
    (hw : ∀ w c, G.inner x w w = 1 → Weight G x w c → c ≠ r → c = t) :
    Module.finrank ℝ (weightSpace G x t) + 2 = n := by
  obtain ⟨u,k,hu,hk⟩ := weight_basis h.kahler h.positive x
  let S := fun c => Finset.univ.filter (fun i => k i = c)
  have hd : Disjoint (S t) (S r) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      ht ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have he : S t ∪ S r = Finset.univ := by
    ext i
    simp only [S,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact or_iff_not_imp_left.mpr fun he => by
      by_contra hn
      exact he (hw _ _ (by simp [hu]) (hk i) hn)
  have hc := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint hd,Finset.card_univ,Fintype.card_fin] at hc
  unfold S at hc
  rwa [weight_count hu hk,weight_count hu hk,hr,finrank_euclideanSpace_fin] at hc

theorem FastSlice.uniform_slow (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q)
    (hz : Module.finrank ℝ (weightSpace G x 0)+4 = n)
    (h₁ : ∀ w c, G.inner p w w = 1 → Weight G p w c → c < r → 0 < c →
      (n+2:ℝ)*c ≤ f x-f p)
    (h₂ : ∀ w c, G.inner q w w = 1 → Weight G q w c → -r < c → c < 0 →
      (n+2:ℝ)*(-c) ≤ f q-f x) :
    ∃ s, 0 < s ∧ s < r ∧ f x-f p = (n+2:ℝ)*s ∧ f q-f x = (n+2:ℝ)*(r-s) ∧
      Module.finrank ℝ (weightSpace G p s) + 2 = n ∧
      Module.finrank ℝ (weightSpace G q (s-r)) + 2 = n := by
  obtain ⟨hd,he,hr,hr',hg⟩ := H.simple_fast hx hp hq hz
  have hgap (u c) (hu : G.inner p u u = 1) (hc : Weight G p u c) (hl : c < r) (hc' : 0 < c) :
      f x-f p = (n+2:ℝ)*c := by
    obtain ⟨v,hv,hw⟩ := H.complement hu hc hc' hl
    have h₃ := h₂ v _ hv hw (by linarith only [hc']) (sub_neg.mpr hl)
    linarith only [hg,h₁ u c hu hc hl hc',h₃]
  obtain ⟨s,hs,hs',⟨v,hv,hw⟩,_⟩ := H.mixed
  have h₀ := hgap v _ hv hw hs' hs
  refine ⟨s,hs,hs',h₀,by linarith only [h₀,hg],
    h.other_rank hr hs'.ne ?_,h.other_rank hr' (by linarith only [hs]) ?_⟩
  · intro w c hu hc hn
    have hl := (abs_le.mp (H.bound p w c (unit_nonzero hu) hc)).2.lt_of_ne hn
    have hpos := (hc.endpoint_signs hu h.soliton h.kahler H.lower).1 (fun y => (H.range y).1)
    have hc' := hpos.lt_of_ne (fun e => unit_nonzero hu (weight_zero_of_rank hd w (by rwa [e])))
    exact mul_left_cancel₀ (by positivity : (n+2:ℝ) ≠ 0)
      ((hgap w c hu hc hl hc').symm.trans h₀)
  intro w c hu hc hn
  have hl := (abs_le.mp (H.bound q w c (unit_nonzero hu) hc)).1.lt_of_ne hn.symm
  have hneg := (hc.endpoint_signs hu h.soliton h.kahler H.upper).2 (fun y => (H.range y).2)
  have hc' := hneg.lt_of_ne (fun e => unit_nonzero hu (weight_zero_of_rank he w (by rwa [← e])))
  obtain ⟨u,hu',hw'⟩ := H.reverse_complement hu hc hc' hl
  have h₃ := hgap u _ hu' hw' (by linarith only [hc']) (by linarith only [hl])
  have h₄ := mul_left_cancel₀ (by positivity : (n+2:ℝ) ≠ 0) (h₃.symm.trans h₀)
  linarith only [h₄]


end Soliton
end AncientKRF
end
