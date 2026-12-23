import KRFRank.WeightedVolume

/-! # Exact affine moments for a list of roots and a finite set of retained points -/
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

/-- Critical points retained in a finite sum, with roots at the remaining levels. -/
structure Selected (G : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n,M;ℝ⟯)
    (m : ℕ) (L : List ℝ) (S : Finset M) : Prop where
  points : ∀ x ∈ S, gradFun G f x = 0 ∧ Module.finrank ℝ (weightSpace G x 0) = 0
  cover : ∀ x, gradFun G f x = 0 →
    (x ∈ S ∧ ∀ y ∈ criticalLevel G f (f x), Module.finrank ℝ (weightSpace G y 0) = 0) ∨
    ∃ z : ℕ, z < m ∧
      (∀ y ∈ criticalLevel G f (f x), Module.finrank ℝ (weightSpace G y 0) ≤ 2*z) ∧
      SmoothRoot (rootsProduct L) (f x) (z+1)

omit [NeZero n] [ConnectedSpace M] [CompactSpace M] [SigmaCompactSpace M] in
theorem Selected.cons (hL : Selected G f m L S) (c : ℝ) :
    Selected G f m (c::L) S := by
  refine ⟨hL.points,fun x hx => ?_⟩
  rcases hL.cover x hx with he|⟨z,hz,hr,hp⟩
  · exact .inl he
  refine .inr ⟨z,hz,hr,?_⟩
  have he : rootsProduct (c::L) = fun t => rootsProduct L t * (t-c) :=
    funext fun t => mul_comm (t-c) _
  rw [he]
  exact hp.mul (by fun_prop)

def signedRatio (G : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ)
    (m : ℕ) (L : List ℝ) (x : M) :=
  (-1:ℝ)^m * (rootsProduct L (f x) / coeff G x m)

theorem FastSlice.selected_integral (H : FastSlice h p q r)
    (hm : n = 2*m) (hL : Selected G f m L S) :
    testMoment G f m (rootsProduct L) =
      (2*Real.pi)^m * ∑ x ∈ S, signedRatio G f m L x := by
  have hp : 0 < m := by have := NeZero.ne n; omega
  rw [H.localized_moment hm (rootsProduct_smooth L) S hL.points hL.cover,
    Localization.mass_value hm hp]
  unfold signedRatio
  rw [← Finset.mul_sum,show (-2:ℝ) = (-1)*2 by norm_num,mul_pow,mul_pow]
  field_simp

theorem FastSlice.affine_selected (H : FastSlice h p q r)
    (hm : n = 2*m) (hL : Selected G f m L S) (hl : L.length = m) (s : ℝ) :
    ((m.factorial:ℝ)*(m+1:ℝ)) * (∫ x, s - f x ∂μg G) =
      (2*Real.pi)^m * ∑ x ∈ S, (((m:ℝ)+1)*s-L.sum-f x) * signedRatio G f m L x := by
  let c := ((m:ℝ)+1)*s - L.sum
  have he := H.selected_integral hm (hL.cons c)
  have hd := rootsProduct_near_top (c::L) m (by simp [hl])
  rw [testMoment,hd,List.sum_cons,integral_const_mul] at he
  have hi (x) : ((m:ℝ)+1)*f x - (c+L.sum) = -((m+1:ℝ)*(s-f x)) := by
    unfold c
    ring
  simp_rw [hi] at he
  rw [integral_neg,integral_const_mul,mul_neg,← mul_assoc,neg_eq_iff_eq_neg] at he
  rw [he,← mul_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [signedRatio,signedRatio,rootsProduct]
  unfold c
  ring


end Soliton
end AncientKRF
end
