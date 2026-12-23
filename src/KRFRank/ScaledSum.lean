import KRFRank.ScaledMiddle

/-! # Contradiction from one positive term and two interior terms -/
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


variable {o y : M}
theorem FastSlice.scaled_false (H : FastSlice h p q r)
    (hm : n = 2*(m+1)) (hv : 1 < m)
    (hd : (o = p ∧ y = q ∧ σ = r ∧ 0 < t) ∨ (o = q ∧ y = p ∧ σ = -r ∧ t < 0))
    (hr : Module.finrank ℝ (weightSpace G o σ) = 2*m)
    (hz : Module.finrank ℝ (weightSpace G o 0) = 0)
    (he : Module.finrank ℝ (weightSpace G y 0) = 2*(m-1))
    {w : Tw o} (hw : w ≠ 0) (ht : Weight G o w t) (hne : t ≠ σ)
    (hg : f q - f p = (n+2:ℝ)*r) : False := by
  have ho : (∀ z, f o ≤ f z) ∨ (∀ z, f z ≤ f o) := by
    rcases hd with ⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩
    · exact .inl fun z => (H.range z).1
    exact .inr fun z => (H.range z).2
  have hy : (∀ z, f y ≤ f z) ∨ (∀ z, f z ≤ f y) := by
    rcases hd with ⟨_,rfl,_,_⟩|⟨_,rfl,_,_⟩
    · exact .inr fun z => (H.range z).2
    exact .inl fun z => (H.range z).1
  have ht' : t ≠ 0 := hd.elim (fun h => h.2.2.2.ne') (fun h => h.2.2.2.ne)
  have hσ : σ ≠ 0 := by
    rcases hd with ⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩
    · exact H.pos.ne'
    exact neg_ne_zero.mpr H.pos.ne'
  have hgap : f y - f o = (n+2:ℝ)*σ := by
    rcases hd with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩
    · exact hg
    linarith only [hg]
  have hdim : Module.finrank ℝ (weightSpace G p 0) + Module.finrank ℝ (weightSpace G q 0) + 4 = n := by
    rcases hd with ⟨h₁,h₂,_,_⟩|⟨h₁,h₂,_,_⟩ <;> subst o y <;> omega
  have hmid (z) (h₁ : f z ≠ f y) (h₂ : f z ≠ f o) : f p < f z ∧ f z < f q := by
    have hu := H.range z
    rcases hd with ⟨h₃,h₄,_,_⟩|⟨h₃,h₄,_,_⟩ <;> subst o y
    · exact ⟨hu.1.lt_of_ne h₂.symm,hu.2.lt_of_ne h₁⟩
    exact ⟨hu.1.lt_of_ne h₁.symm,hu.2.lt_of_ne h₂⟩
  have hi (z) (hz' : gradFun G f z = 0) (hne' : f z ≠ f y) :
      Module.finrank ℝ (weightSpace G z 0) = 0 := by
    by_cases he' : f z = f o
    · exact (H.extreme_rank ho he' 0).trans hz
    exact H.tight_middle hdim hz' (hmid _ hne' he').1 (hmid _ hne' he').2
  obtain ⟨S,hS,hs⟩ := H.power_sum hm (by omega) (f y)
    (fun _ h => ((H.extreme_rank hy h.2 0).trans he).le) hi
  have hso : o ∈ S := (hS o).mpr ⟨extreme_critical G ho rfl,by
    intro h
    rw [h,sub_self] at hgap
    exact (mul_ne_zero (by positivity) hσ) hgap.symm⟩
  have hle (z) (hsz : z ∈ S) (hzo : z ≠ o) : scaledTerm G f m y t z ≤ -(n+2:ℝ)^m := by
    obtain ⟨hc,hu⟩ := (hS z).mp hsz
    obtain ⟨h₁,h₂⟩ := hmid z hu (fun h' => hzo (H.isolated_extreme ho hz h'))
    exact H.scaled_middle hm hv hd hr he hw ht hne hc h₁ h₂
  have hh (z) (hc : gradFun G f z = 0) (hl : f p < f z) (hu : f z < f q) :
      z ∈ S ∧ z ≠ o := by
    rcases hd with ⟨h₃,h₄,_,_⟩|⟨h₃,h₄,_,_⟩ <;> subst o y
    · exact ⟨(hS z).mpr ⟨hc,hu.ne⟩,fun e => hl.ne' (congrArg f e)⟩
    exact ⟨(hS z).mpr ⟨hc,hl.ne'⟩,fun e => hu.ne (congrArg f e)⟩
  obtain ⟨x,z,hx,hz',hp,hl,hq⟩ := H.four_levels
  obtain ⟨hx₁,hx₂⟩ := hh x hx hp (hl.trans hq)
  obtain ⟨hz₁,hz₂⟩ := hh z hz' (hp.trans hl) hq
  have hn := negative_sum S (scaledTerm G f m y t) (by positivity : 0 < (n+2:ℝ)^m)
    hso (h.scaled_end hm hr hw ht hne ht' hσ hgap) hle hx₁ hz₁ hx₂ hz₂
      (fun e => hl.ne' (congrArg f e))
  unfold scaledTerm at hn
  rw [← Finset.mul_sum,hs,mul_zero] at hn
  exact lt_irrefl _ hn


end Soliton
end AncientKRF
end
