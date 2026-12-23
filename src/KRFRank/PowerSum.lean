import KRFRank.ExceptionalBound

/-! # Power sum when the critical points away from one level are nondegenerate -/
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
variable [NeZero n] {h : StrictShrinker G J f}

theorem FastSlice.power_sum (H : FastSlice h p q r) (hm : n = 2*(m+1)) (hv : 0 < m)
    (c : ℝ) (hr : ∀ y ∈ criticalLevel G f c, Module.finrank ℝ (weightSpace G y 0) ≤ 2*(m-1))
    (hz : ∀ x, gradFun G f x = 0 → f x ≠ c → Module.finrank ℝ (weightSpace G x 0) = 0) :
    ∃ S : Finset M, (∀ x, x ∈ S ↔ gradFun G f x = 0 ∧ f x ≠ c) ∧
      ∑ x ∈ S, (c - f x)^m / coeff G x (m+1) = 0 := by
  classical
  have hf : {x | gradFun G f x = 0 ∧ f x ≠ c}.Finite :=
    h.finite_nondegenerate.subset (fun x hx => ⟨hx.1,hz x hx.1 hx.2⟩)
  let S := hf.toFinset
  have hs (x) : x ∈ S ↔ gradFun G f x = 0 ∧ f x ≠ c := hf.mem_toFinset
  refine ⟨S,hs,?_⟩
  let P := fun t : ℝ => (t-c)^m
  have hp : ContDiff ℝ ∞ P := by unfold P; fun_prop
  have he : P = rootsProduct (List.replicate m c) :=
    funext fun t => (rootsProduct_replicate c m t).symm
  have hd : testMoment G f (m+1) P = 0 := by
    rw [testMoment,he,iteratedDeriv_succ,rootsProduct_top _ m (by simp)]
    simp
  have hS (x) (hx : x ∈ S) : gradFun G f x = 0 ∧ Module.finrank ℝ (weightSpace G x 0) = 0 :=
    ⟨((hs x).mp hx).1,hz x ((hs x).mp hx).1 ((hs x).mp hx).2⟩
  have hl := H.localized_moment hm hp S hS
  have ht : testMoment G f (m+1) P = (-2)^(m+1) * (m+1).factorial *
      (Localization.mass n (m+1) * ∑ x ∈ S, P (f x) / coeff G x (m+1)) := by
    apply hl
    intro x hx
    by_cases he' : f x = c
    · rw [he']
      refine .inr ⟨m-1,by omega,hr,?_⟩
      rw [Nat.sub_add_cancel hv]
      exact ⟨fun _ => 1,contDiff_const,fun _ => (mul_one _).symm⟩
    exact .inl ⟨(hs x).mpr ⟨hx,he'⟩,fun y hy => hz y hy.1 (fun he => he' (hy.2.symm.trans he))⟩
  rw [hd,eq_comm] at ht
  have hn : (-2:ℝ)^(m+1) * (m+1).factorial ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn)).resolve_left
    (Localization.mass_pos hm).ne'
  calc
    _ = (-1:ℝ)^m * ∑ x ∈ S, P (f x) / coeff G x (m+1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_div_assoc]
      unfold P
      rw [← mul_pow,neg_one_mul,neg_sub]
    _ = 0 := by rw [hh,mul_zero]

end Soliton
end AncientKRF
end
