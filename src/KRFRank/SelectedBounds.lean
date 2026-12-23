import KRFRank.SelectedIntegral
import KRFRank.TwoWeights

/-! # Integral bounds expressed only in critical values and signed weight products -/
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


open Newton
variable [NeZero n] {h : StrictShrinker G J f} {L : List ℝ} {S : Finset M}

theorem FastSlice.selected_bound (H : FastSlice h p q r)
    (hm : n = 2*m) (hv : normalizedShrinkerMass G f ≤ 1)
    (hL : Selected G f m L S) (hl : L.length = m) (s : ℝ) :
    (∑ x ∈ S, (((m:ℝ)+1)*(1+s)-L.sum-f x) * signedRatio G f m L x) ≤
      (m.factorial:ℝ)*(m+1:ℝ)*Real.exp s*2^m := by
  have hi := mul_le_mul_of_nonneg_left (affine_volume hm hv s)
    (show 0 ≤ (m.factorial:ℝ)*(m+1:ℝ) by positivity)
  rw [H.affine_selected hm hL hl (1+s)] at hi
  apply le_of_mul_le_mul_left _ (show 0 < (2*Real.pi)^m by positivity)
  refine hi.trans_eq ?_
  rw [show 4*Real.pi = (2*Real.pi)*2 by ring,mul_pow (2*Real.pi) 2]
  ring

theorem FastSlice.selected_strict (H : FastSlice h p q r)
    (hm : n = 2*m) (hL : Selected G f m L S) (hl : L.length = m) :
    (∑ x ∈ S, (((m:ℝ)+1)*m-L.sum-f x) * signedRatio G f m L x) < 0 := by
  have h₀ := first_moment_pos h.soliton h.normalized ⟨p,q,H.gap.ne⟩
  have heq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)/2 = m := by
    rw [finrank_euclideanSpace_fin,hm,Nat.cast_mul,Nat.cast_ofNat]; ring
  rw [heq] at h₀
  have hh : (∫ x, (m:ℝ) - f x ∂μg G) < 0 := by
    simpa only [neg_sub] using (show (∫ x, -(f x - (m:ℝ)) ∂μg G) < 0 by
      rw [integral_neg]; exact neg_neg_of_pos h₀)
  have ht := mul_neg_of_pos_of_neg (show 0 < (m.factorial:ℝ)*(m+1:ℝ) by positivity) hh
  rw [H.affine_selected hm hL hl m] at ht
  exact neg_of_mul_neg_right ht (by positivity)


end Soliton
end AncientKRF
end
