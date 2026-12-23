import KRFRank.EndVolume

/-! # The two endpoint mass estimates in the common speed case -/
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


omit [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M] in
theorem TwoLevels.estimates (h : TwoLevels G f m d e r p q)
    (hs : gradientRicciSoliton G f 1) (hn : hamiltonNormalized G f 1) :
    EndEstimate G f 1 (f p) r d ∧ EndEstimate G f (-1) (f q) r e := by
  have hid (x : M) : f x - m = gradSq G f x - ΔG G f x := by
    have hh := centered hs hn x
    have he : (n : ℝ)/2 = m := by rw [h.dim,Nat.cast_mul,Nat.cast_ofNat]; ring
    rw [finrank_euclideanSpace_fin,he] at hh
    exact hh
  constructor
  · refine ⟨one_pow _,h.speed.1,h.left.1,fun x => ?_,fun x => ?_,fun x => ?_⟩
    · rw [one_mul]
      exact sub_nonneg.mpr (h.range x).1
    · rw [one_mul]
      exact h.rising x
    rw [h.lower]
    linarith only [hid x,gradSq_nonneg G f x]
  refine ⟨by norm_num,h.speed.1,h.right.1,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [neg_one_mul,neg_sub]
    exact sub_nonneg.mpr (h.range x).2
  · rw [neg_one_mul,neg_sub]
    exact h.falling x
  rw [h.upper]
  linarith only [hid x]

omit [ConnectedSpace M] in
theorem TwoLevels.endpoint_volume (h : TwoLevels G f m d e r p q)
    (hs : gradientRicciSoliton G f 1) (hn : hamiltonNormalized G f 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      (μg G).real {x | f x - f p ≤ ε} ≤ C * ε^d ∧
      (μg G).real {x | f q - f x ≤ ε} ≤ C * ε^e := by
  obtain ⟨ha,hb⟩ := h.estimates hs hn
  obtain ⟨A,hA,h₁⟩ := ha.volume
  obtain ⟨B,_,h₂⟩ := hb.volume
  refine ⟨max A B,hA.trans (le_max_left _ _),fun ε hε => ⟨?_,?_⟩⟩
  · simpa only [one_mul] using (h₁ ε hε).trans
      (mul_le_mul_of_nonneg_right (le_max_left A B) (pow_nonneg hε.le _))
  simpa only [neg_one_mul,neg_sub] using (h₂ ε hε).trans
    (mul_le_mul_of_nonneg_right (le_max_right A B) (pow_nonneg hε.le _))

end Soliton
end AncientKRF
end
