import KRFRank.DominantWeight

/-! # The linear localization relation at the full finite critical set -/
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
variable {x y : M} {a b t : ℝ} {H : FastSlice h p q r}

theorem FastSlice.linear_six (H : FastSlice h p q r) (hn : n = 6) :
    ∃ S : Finset M, (∀ x, x ∈ S ↔ gradFun G f x = 0) ∧
      ∑ x ∈ S, (3-f x) / coeff G x 3 = 0 := by
  classical
  have hf := h.finite_six hn ⟨p,q,H.gap.ne⟩
  let S := hf.toFinset
  have hs (x) : x ∈ S ↔ gradFun G f x = 0 := hf.mem_toFinset
  refine ⟨S,hs,?_⟩
  have hp : ContDiff ℝ ∞ (rootsProduct [3]) := by simp only [rootsProduct]; fun_prop
  have hl := H.localized_moment (m := 3) hn hp S
    (fun x hx => ⟨(hs x).mp hx,H.nondegenerate_six hn ((hs x).mp hx)⟩)
    (fun x hx => .inl ⟨(hs x).mpr hx, fun _ hy => H.nondegenerate_six hn hy.1⟩)
  have hd : testMoment G f 3 (rootsProduct [3]) = 0 := by
    rw [testMoment,iteratedDeriv_succ,iteratedDeriv_succ,rootsProduct_top _ 1 rfl]
    simp
  rw [hd,eq_comm] at hl
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left
    (by norm_num [Nat.factorial]))).resolve_left (Localization.mass_pos (n := n) (m := 3) hn).ne'
  simp only [rootsProduct,mul_one] at he
  simp_rw [← neg_sub (f _) 3,neg_div,Finset.sum_neg_distrib,he,neg_zero]


end Soliton
end AncientKRF
end
