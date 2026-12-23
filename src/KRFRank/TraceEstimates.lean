import KRFRank.TraceIndices
import KRFRank.StrictEndMoment

/-! # Two endpoint estimates with one strict trace margin -/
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
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


variable [NeZero n] {h : StrictShrinker G J f}

theorem FastSlice.trace_estimates (H : FastSlice h p q r) (hm : n = 2*m) :
    ∃ d e : ℕ, d + e = m ∧ 2*d*r ≤ (m:ℝ) - f p ∧ f q - m ≤ 2*((e:ℝ)+1)*r ∧
      EndEstimate G f 1 (f p) r d ∧ EndEstimate G f (-1) (f q) r e ∧
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → endMoment G f (-1) (f q) t e ≤ C := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨d,e,hd,he,hde,h₁,h₂,h₃⟩ := H.trace_indices hm
  have hid (x : M) : f x - m = gradSq G f x - ΔG G f x := by
    have hh := centered h.soliton h.normalized x
    have heq : (n : ℝ)/2 = m := by rw [hm,Nat.cast_mul,Nat.cast_ofNat]; ring
    rw [finrank_euclideanSpace_fin,heq] at hh
    exact hh
  have hL : EndEstimate G f 1 (f p) r d := by
    refine ⟨one_pow _,H.pos,hd,fun x => ?_,fun x => ?_,fun x => ?_⟩
    · rw [one_mul]
      exact sub_nonneg.mpr (H.range x).1
    · rw [one_mul]
      exact H.bound.gradient_slope h.kahler h.positive h.soliton h.normalized (Or.inl rfl)
        (fun z => mul_le_mul_of_nonneg_left (H.range z).1 H.pos.le) x
    linarith only [hid x,gradSq_nonneg G f x,h₁]
  have hR : EndEstimate G f (-1) (f q) r e := by
    refine ⟨by norm_num,H.pos,he,fun x => ?_,fun x => ?_,fun x => ?_⟩
    · rw [neg_one_mul,neg_sub]
      exact sub_nonneg.mpr (H.range x).2
    · have ha := H.bound.gradient_slope h.kahler h.positive h.soliton h.normalized (Or.inr rfl)
        (p := q) (fun z => mul_le_mul_of_nonpos_left (H.range z).2 (neg_nonpos.mpr H.pos.le)) x
      linarith only [ha]
    linarith only [hid x,h₂]
  exact ⟨d,e,hde,h₁,h₃,hL,hR,hR.tight (sub_pos.mpr h₂) (fun x => by linarith only [hid x])⟩

end Soliton
end AncientKRF
end
