import KRFRank.FastPair
import KRFRank.ThreeValues

/-! # Three weights counted with complex multiplicity -/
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

def Triple (G : SmoothRiemannianMetric I₁ M) (x : M) (a b c : ℝ) : Prop :=
  ∃ (u : Module.Basis (Fin Rk) ℝ (Tw x)) (w : Fin Rk → ℝ),
    (∀ i j, G.inner x (u i) (u j) = if i=j then 1 else 0) ∧
    (∀ i, Weight G x (u i) (w i)) ∧ ThreeValues w a b c

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem StrictShrinker.triple (h : StrictShrinker G J f) (hn : n = 6) (x : M) :
    ∃ a b c, Triple G x a b c := by
  obtain ⟨u,w,hu,hw⟩ := weight_basis h.kahler h.positive x
  obtain ⟨a,b,c,hv⟩ := (paired_spectrum h.kahler hu hw).three_values
    (by rw [Fintype.card_fin,finrank_euclideanSpace_fin,hn])
  exact ⟨a,b,c,u,w,hu,hw,hv⟩

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.count (D : Triple G x a b c) (t : ℝ) :
    Module.finrank ℝ (weightSpace G x t) =
      (if a=t then 2 else 0) + (if b=t then 2 else 0) + (if c=t then 2 else 0) := by
  obtain ⟨u,w,hu,hw,hv⟩ := D
  rw [← weight_count hu hw]
  exact hv.count t

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.mem (D : Triple G x a b c) (hv : v ≠ 0) (hw : Weight G x v t) :
    t = a ∨ t = b ∨ t = c := by
  obtain ⟨u,w,hu,hw',hv'⟩ := D
  obtain ⟨i,rfl⟩ := hw.in_basis hv hu hw'
  exact hv'.mem i

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.first (D : Triple G x a b c) :
    0 < Module.finrank ℝ (weightSpace G x a) := by
  simp only [D.count,ite_true]
  omega

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.swap (D : Triple G x a b c) : Triple G x b a c := by
  obtain ⟨u,w,hu,hw,hv⟩ := D
  exact ⟨u,w,hu,hw,fun F => by rw [hv F,add_comm (F a) (F b)]⟩

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.flip (D : Triple G x a b c) : Triple G x a c b := by
  obtain ⟨u,w,hu,hw,hv⟩ := D
  exact ⟨u,w,hu,hw,fun F => by rw [hv F,add_right_comm (F a)]⟩

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.product (D : Triple G x a b c) : coeff G x 3 = a*b*c := by
  obtain ⟨u,w,hu,hw,hv⟩ := D
  exact hv.product (trace_law hw)

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.value (D : Triple G x a b c) (h : StrictShrinker G J f)
    (hn : n = 6) (hx : gradFun G f x = 0) : f x = 3 - 2*(a+b+c) := by
  obtain ⟨u,w,hu,hw,hv⟩ := D
  have he : ∑ i, w i = 2*(a+b+c) := hv id
  rw [← critical_scalar h.normalized hx,weight_trace hu hw,he,finrank_euclideanSpace_fin,hn]
  norm_num


omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.relabel (D : Triple G x a b c) (ht : 0 < Module.finrank ℝ (weightSpace G x t)) :
    ∃ s k, Triple G x t s k := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank ht
  rcases D.mem (unit_nonzero hv) hw with rfl|rfl|rfl
  · exact ⟨_,_,D⟩
  · exact ⟨_,_,D.swap⟩
  exact ⟨_,_,D.flip.swap⟩

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.right (D : Triple G x a b c) :
    0 < Module.finrank ℝ (weightSpace G x c) := D.flip.swap.first

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.simple (D : Triple G x a b c)
    (he : Module.finrank ℝ (weightSpace G x a) = 2) : b ≠ a ∧ c ≠ a := by
  simp only [D.count,ite_true] at he
  constructor <;> intro e <;> simp only [e,ite_true] at he <;> omega

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.adjoin (D : Triple G x a b c) (ht : t ≠ a)
    (hr : 0 < Module.finrank ℝ (weightSpace G x t)) : t = b ∨ t = c := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hr
  exact (D.mem (unit_nonzero hv) hw).resolve_left ht

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem Triple.basisValues (D : Triple G x a b c)
    {P : ℝ → Prop} (ha : P a) (hb : P b) (hc : P c) :
    ∀ w d, w ≠ 0 → Weight G x w d → P d := by
  intro w d hw hd
  rcases D.mem hw hd with rfl|rfl|rfl
  · exact ha
  · exact hb
  exact hc

end Soliton
end AncientKRF
end
