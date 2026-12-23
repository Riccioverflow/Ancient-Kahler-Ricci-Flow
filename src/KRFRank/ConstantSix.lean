import KRFRank.OtherPeriod

/-! # Rigidity of compact strictly bisectionally positive shrinkers in real dimension six -/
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
open Newton
variable {c d k l s : ℝ}
variable {P Q z : M} {L B : ℝ}
variable {D : SixSpectrum H P Q σ a b c d}

theorem DirectedSaddle.oriented {E : SixAxis H P Q σ} (W : DirectedSaddle E z t) :
    ∃ j k, Triple G z (σ*t) (σ*j) (σ*k) ∧
      (-t ≤ j ∧ j ≤ t) ∧ (-t ≤ k ∧ k ≤ t) ∧ (j < 0 ∨ k < 0) := by
  have ht := W.side.pos
  have hz := W.side.critical
  obtain ⟨v,u,_,hv,hw,hl,hm,_⟩ := h.fixed_step ht hz W.side.fixed (E.gt W.high)
  have he : |u| = t := le_antisymm (W.bound _ _ (unit_nonzero hv) hw) hm
  have hu : u = σ*t := by rw [← he,← E.mag u,abs_of_pos hl,E.twice]
  obtain ⟨_,_,_,Z⟩ := h.triple E.dim z
  obtain ⟨l,s,Z'⟩ := Z.relabel (weight_rank_pos hv hw)
  rw [hu] at Z'
  have hl' {w} (hr : 0 < Module.finrank ℝ (weightSpace G z w)) :
      -t ≤ σ*w ∧ σ*w ≤ t := by
    obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hr
    rw [← abs_le,E.mag]
    exact W.bound _ _ (unit_nonzero hv) hw
  refine ⟨σ*l,σ*s,by rwa [E.twice,E.twice],hl' Z'.swap.first,hl' Z'.right,?_⟩
  have hm' : Triple G z (-σ*(-t)) (-σ*(-(σ*l))) (-σ*(-(σ*s))) := by
    rwa [neg_mul_neg,neg_mul_neg,neg_mul_neg,E.twice,E.twice]
  have hn := E.reverse.positive hz W.side.ne hm'
  simp only [neg_pos] at hn
  exact hn.resolve_left ht.not_gt

theorem DirectedSaddle.large_nonpos (W : DirectedSaddle D.axis z d) :
    (3-f z)/coeff G z 3 ≤ 0 := by
  obtain ⟨j,k,Z,hj,hk,hn⟩ := W.oriented
  have hd := W.side.pos
  have hz := W.side.critical
  obtain ⟨_,u,v,w,T,_,hv,hw⟩ := D.axis.arrive hd hz Z hj.2 hk.2
  have hsign : 0 ≤ j ∨ 0 ≤ k := by
    have h₁ := D.contains T D.last.first
    have h₂ := D.contains T D.last.swap.first
    rcases h₁ with e|e|e
    · rcases h₂ with g|g|g
      · linarith only [e,g,D.reverse.mid]
      · exact .inl (by linarith only [g,hv.gap,D.reverse.mid])
      exact .inr (by linarith only [g,hw.gap,D.reverse.mid])
    · exact .inl (by linarith only [e,hv.gap])
    exact .inr (by linarith only [e,hw.gap])
  rw [D.axis.term hz Z]
  rcases hsign with he|he
  · have hneg := hn.resolve_left he.not_gt
    exact div_nonpos_of_nonneg_of_nonpos (by linarith only [he,hk.1])
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le he) hneg.le)
  have hneg := hn.resolve_right he.not_gt
  exact div_nonpos_of_nonneg_of_nonpos (by linarith only [he,hj.1])
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd.le hneg.le) he)

variable [SigmaCompactSpace M]

theorem FastSlice.not_six (H : FastSlice h p q r) (hn : n = 6) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,D,U⟩ := H.upper_pair hn
  obtain ⟨_,V⟩ := U.other
  obtain ⟨_,Z,hpos⟩ := V.positive_point
  exact hpos.not_ge (Z.large_nonpos (D := D))

theorem StrictShrinker.constant_six (h : StrictShrinker G J f) (hn : n = 6) (x y : M) :
    f x = f y := by
  by_contra hne
  obtain ⟨_,_,_,H⟩ := h.fast_slice ⟨x,y,hne⟩
  exact H.not_six hn


end Soliton
end AncientKRF
end
