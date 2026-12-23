import KRFRank.ImprovedRatio

/-! # Controlling the center of the affine test at every intermediate point -/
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


variable {H : FastSlice h p q r}

theorem ThreeSaddle.center (S : ThreeSaddle H x a b d 0 e) (he : 0 < e) (hm : n = 2*m) :
    (d+1:ℝ)*f p + f x + (e+1:ℝ)*f q ≤ ((m:ℝ)+1)*m + (e+1:ℝ) := by
  obtain ⟨v,hv,hv'⟩ := S.down
  have hh : b*a < 0 := mul_neg_of_neg_of_pos S.neg S.pos
  have hdim : n = 2*(d+e+2) := by simpa using S.dim
  have hi : n < Module.finrank ℝ (weightSpace G x a) + Module.finrank ℝ (weightSpace G p r) +
      Module.finrank ℝ (weightSpace G p 0) := by
    rw [S.plus,S.fast_rank,S.bottom]
    omega
  have hs (w c) (hw : w ≠ 0) (hc : Weight G x w c) : c = b ∨ b*c ≤ 0 := by
    rcases S.spectrum w c hw hc with h₁|h₁|h₁
    · exact .inr (by rw [h₁]; exact hh.le)
    · exact .inl h₁
    exact .inr (by rw [h₁,mul_zero])
  obtain ⟨_,hl⟩ := H.terminal_gap S.critical hv hv' S.neg.ne
    (fun z => mul_le_mul_of_nonpos_left (H.range z).1 S.neg.le) hs hh H.pos.ne' hi
  have ht := h.terminal_trace (σ := 1) (a := -b) H.lower H.pos.ne' (fun w c hw hw' h₀ => by
    rw [one_mul]
    apply le_of_mul_le_mul_left _ (neg_pos.mpr S.neg)
    linarith only [hl w c hw hw' h₀])
  rw [S.fast_rank,S.bottom] at ht
  push_cast at ht
  have h₀ : (m:ℝ) = d+1+(e+1:ℝ) := by exact_mod_cast (show m = d+1+(e+1) by omega)
  have hn : (n:ℝ) = 2*(m:ℝ) := by exact_mod_cast hm
  have h₁ := S.trace
  have h₂ := S.jump
  rw [hn,h₀] at ht h₁ h₂
  have hu : 2*(r+b-a) ≤ 1 := by linarith only [H.small,S.pos,S.neg]
  rw [h₀]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (d+1+(e+1):ℝ)),h₁,
    congrArg (fun z => (e+1:ℝ)*z) h₂,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (e+1:ℝ))]

theorem FastSlice.tight_center (H : FastSlice h p q r)
    (hd : Module.finrank ℝ (weightSpace G p 0) = 2*d)
    (he : Module.finrank ℝ (weightSpace G q 0) = 2*e)
    (hm : n = 2*m) (ht : d+e+2 = m) (he' : 0 < e)
    (hy : gradFun G f x = 0) (hx₁ : f p < f x) (hx₂ : f x < f q) :
    (d+1:ℝ)*f p + f x + (e+1:ℝ)*f q ≤ ((m:ℝ)+1)*m + (e+1:ℝ) := by
  by_contra! hn'
  have hi : ((m:ℝ)+1)*m < (d+1:ℝ)*f p + f x + (e+1:ℝ)*f q := by
    exact lt_trans (by linarith only [show (0:ℝ) < e+1 by positivity]) hn'
  apply hn'.not_ge
  have hz := H.tight_middle (by omega) hy hx₁ hx₂
  obtain ⟨a,b,v,u,hv,hv',hu,hu',ha,hb,hw,_,_,_,h₁,h₂⟩ := H.saddle_ranks hy hx₁ hx₂
  have h₃ := three_ranks h x ha hb
  have h₄ : Module.finrank ℝ (weightSpace G x a) = 2*(e+1) := by omega
  have h₅ : Module.finrank ℝ (weightSpace G x b) = 2*(d+1) := by omega
  have hs := three_spectrum (x := x) h ha hb (by omega)
  refine ThreeSaddle.center (H := H) (a := a) (b := b) (d := d) (x := x) ?_ he' hm
  refine ⟨hy,hx₁,hx₂,ha,hb,hw,⟨v,hv,hv'⟩,⟨u,hu,hu'⟩,by omega,
    hd,hz,he,h₄,h₅,hs,?_,?_⟩
  · rw [three_trace h hy ha hb hs,h₄,h₅]
    push_cast
    ring
  have hcast : (n:ℝ)/2 = m := by rw [hm]; push_cast; ring
  simpa only [hcast,Nat.cast_zero,zero_add,one_mul] using hi





end Soliton
end AncientKRF
end
