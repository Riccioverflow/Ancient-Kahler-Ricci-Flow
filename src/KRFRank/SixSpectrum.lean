import KRFRank.NoRepeated

/-! # The three distinct weights at each endpoint in real dimension six -/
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
variable [SigmaCompactSpace M] {S : Finset M}

structure SixSpectrum (H : FastSlice h p q r) (P Q : M) (σ a b c d : ℝ) : Prop where
  axis : SixAxis H P Q σ
  left : 0 < a
  mid : a < b
  right : 0 < c
  outer : a+d = r
  inner : b+c = r
  first : Triple G P (σ*b) (σ*a) (σ*r)
  last : Triple G Q (-σ*d) (-σ*c) (-σ*r)

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SixSpectrum.reverse (D : SixSpectrum H P Q σ a b c d) :
    SixSpectrum H Q P (-σ) c d a b := by
  refine ⟨D.axis.reverse,D.right,?_,D.left,?_,?_,D.last,by rw [neg_neg]; exact D.first⟩
  · linarith only [D.mid,D.outer,D.inner]
  · linarith only [D.inner]
  linarith only [D.outer]

omit [CompactSpace M] [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem StrictShrinker.pair_triple (h : StrictShrinker G J f) (hn : n = 6)
    (ha : 0 < Module.finrank ℝ (weightSpace G x a))
    (hb : 0 < Module.finrank ℝ (weightSpace G x b)) (he : a ≠ b) :
    ∃ c, Triple G x a c b := by
  obtain ⟨_,_,_,D⟩ := h.triple hn x
  obtain ⟨s,t,T⟩ := D.relabel ha
  rcases T.adjoin he.symm hb with e|e
  · exact ⟨t,by rw [e]; exact T.flip⟩
  exact ⟨s,by rwa [e]⟩

theorem FastSlice.distinct_ends (H : FastSlice h p q r) (hn : n = 6) :
    ∃ a b, 0 < a ∧ a < b ∧ b < r ∧ Triple G p a b r ∧ Triple G q (a-r) (b-r) (-r) := by
  obtain ⟨a,ha,hl,⟨_,hv,hw⟩,_,hu,hz⟩ := H.mixed
  obtain ⟨_,h₁,h₂⟩ := H.first
  obtain ⟨_,h₃,h₄⟩ := H.last
  obtain ⟨b,U⟩ := h.pair_triple hn (weight_rank_pos hv hw) (weight_rank_pos h₁ h₂) hl.ne
  obtain ⟨s,V⟩ := h.pair_triple hn (weight_rank_pos hu hz) (weight_rank_pos h₃ h₄)
    (by linarith only [ha])
  have E : SixAxis H p q 1 := ⟨hn,.inl ⟨rfl,rfl,rfl⟩⟩
  have hgap := H.trace_gap
  rw [U.value h hn H.lower,V.value h hn H.upper,U.count,
    ite_eq_right hl.ne,(H.nullity_six hn).2] at hgap
  have hn' : (n:ℝ) = 6 := by exact_mod_cast hn
  rw [hn'] at hgap
  have hc : 0 < r-a := sub_pos.mpr hl
  have he : a+(r-a) = r := by ring
  have hh : -1*(r-a) = a-r := by ring
  by_cases hr : b = r
  · subst b
    norm_num at hgap
    have eq : s = -r := by linarith only [hgap]
    subst s
    have D : RepeatedEnds H p q 1 a (r-a) :=
      ⟨E,ha,hc,he,.inr ⟨by simpa using U,by rw [hh,neg_one_mul]; exact V⟩⟩
    exact D.impossible.elim
  rw [ite_eq_right hr] at hgap
  norm_num at hgap
  have eq : s = b-r := by linarith only [hgap]
  subst s
  obtain ⟨w,hw',hw''⟩ := unit_of_weight_rank U.swap.first
  have hpos := (hw''.endpoint_signs hw' h.soliton h.kahler H.lower).1 (fun y => (H.range y).1)
  have hb := hpos.lt_of_ne (fun e => unit_nonzero hw'
    (weight_zero_of_rank (H.nullity_six hn).1 w (by rwa [e])))
  have hbr := (abs_le.mp (H.bound _ _ _ (unit_nonzero hw') hw'')).2.lt_of_ne hr
  rcases lt_trichotomy a b with h|e|h
  · exact ⟨a,b,ha,h,hbr,U,V⟩
  · subst b
    have D : RepeatedEnds H p q 1 a (r-a) :=
      ⟨E,ha,hc,he,.inl ⟨by simpa using U,by rw [hh,neg_one_mul]; exact V⟩⟩
    exact D.impossible.elim
  exact ⟨b,a,hb,h,hl,U.swap,V.swap⟩

theorem FastSlice.spectrum_six (H : FastSlice h p q r) (hn : n = 6) :
    ∃ a b c d, SixSpectrum H p q 1 a b c d := by
  obtain ⟨a,b,ha,ho,hb,U,V⟩ := H.distinct_ends hn
  refine ⟨a,b,r-b,r-a,⟨hn,.inl ⟨rfl,rfl,rfl⟩⟩,ha,ho,sub_pos.mpr hb,by ring,by ring,?_,?_⟩
  · simpa using U.swap
  rw [show -1*(r-a) = a-r by ring,show -1*(r-b) = b-r by ring,neg_one_mul]
  exact V


end Soliton
end AncientKRF
end
