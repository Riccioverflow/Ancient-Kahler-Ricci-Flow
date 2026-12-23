import KRFRank.TightRatio

/-! # A saddle satisfying the strict first moment inequality with no bound on the number of levels -/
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

variable {x : M}

omit [SigmaCompactSpace M] in
theorem FastSlice.ratio_lower (H : FastSlice h p q r)
    (hd : Module.finrank ℝ (weightSpace G p 0) = 2*d)
    (he : Module.finrank ℝ (weightSpace G q 0) = 2*e)
    (hm : n = 2*m) (ht : d+e+2 = m)
    (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q) :
    (n+2:ℝ)^m ≤ signedRatio G f m (endList (f p) (f q) (d+1) (e+1)) x := by
  obtain ⟨a,b,ha,hb,_,⟨u,hu,hu'⟩,⟨v,hv,hv'⟩,_,_,hr⟩ :=
    H.tight_ratio hd he hm ht hx hp hq
  have h₁ : (n+2:ℝ) ≤ (f x-f p)/(-b) := (le_div_iff₀ (neg_pos.mpr hb)).mpr
    (by linarith only [(H.sharp_bounds hx hv hv').1])
  have h₂ : (n+2:ℝ) ≤ (f q-f x)/a := (le_div_iff₀ ha).mpr
    (by linarith only [(H.sharp_bounds hx hu hu').2])
  rw [hr,show m = d+1+(e+1) by omega,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) (pow_le_pow_left₀ (by positivity) h₂ _)
    (by positivity) (pow_nonneg (le_trans (by positivity) h₁) _)

theorem FastSlice.tight_moment (H : FastSlice h p q r)
    (hd : Module.finrank ℝ (weightSpace G p 0) = 2*d)
    (he : Module.finrank ℝ (weightSpace G q 0) = 2*e)
    (hm : n = 2*m) (ht : d+e+2 = m) :
    ∃ x, gradFun G f x = 0 ∧ f p < f x ∧ f x < f q ∧
      ((m:ℝ)+1)*m < (d+1:ℝ)*f p + f x + (e+1:ℝ)*f q := by
  obtain ⟨S,hL,hS,_⟩ := H.tight_selection hm hd he ht
  have h₀ := H.selected_strict hm hL (by rw [endList_length]; omega)
  by_contra! hn
  apply h₀.not_ge
  refine Finset.sum_nonneg (fun x hx => ?_)
  obtain ⟨hx',hp,hq⟩ := (hS x).mp hx
  have hr := H.ratio_lower hd he hm ht hx' hp hq
  refine mul_nonneg ?_ (le_trans (by positivity) hr)
  rw [endList_sum]
  push_cast
  linarith only [hn x hx' hp hq]


end Soliton
end AncientKRF
end
