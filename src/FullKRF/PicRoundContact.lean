import FullKRF.ConeRound
import FullKRF.PicEinstein

/-! # The reaction bound at a minimum of complex sectional curvature on an Einstein metric -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

omit [SigmaCompactSpace M]
variable {k R : ℝ}

def Lower (G : SmoothRiemannianMetric Iₙ M) (k : ℝ) :=
  ∀ y : M, ∀ u v : TangentSpace Iₙ y × TangentSpace Iₙ y, Balanced G u v → k ≤ sec G u v

theorem Lower.cone (h : Lower G k)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) :
    (lowered (coordinates G e) k).PositiveCone := by
  apply of_ortho
  intro z w hu
  rw [hu.lowered,sub_nonneg,← sec_lift]
  exact h _ _ _ ((lift_balanced he _ _).mpr hu)

theorem Inward.at_min (hi : Inward G) (h : Lower G k)
    (hc : ∀ y, metricScalarAt G y = R) (hR : 0 < R)
    (hu : Balanced G u v) (hz : sec G u v = k) :
    2 * value (curvatureQuadraticCombination G (metricRm04 G) x) u v ≤
      2 * (k/R) * normSq0S G x 2 (metricRicciAt G x) := by
  let P := fun (a b : ℝ) (z : ℂ) => a = 1 ∧ b = 1 ∧ z = 0
  have he (y : M) (u v : TangentSpace Iₙ y × TangentSpace Iₙ y) :
      upper G 1 0 (k/R) u v = k - sec G u v := by
    rw [upper,value_rm,hc,div_mul_cancel₀ _ hR.ne']
    ring
  have hp : supports P G 1 0 (k/R) := by
    intro y u v ht
    rw [he,sub_nonpos]
    exact h y u v ⟨ht.1,ht.2.1,ht.2.2⟩
  have hh := hi _ _ _ _ hp x u v ⟨hu.first,hu.second,hu.perp⟩ (by rw [he,hz,sub_self])
  unfold source at hh
  linarith only [hh]

theorem Inward.round_contact [NeZero n] (hi : Inward G) (h : Lower G k)
    (hc : ∀ y, metricScalarAt G y = R) (hR : 0 < R)
    (hf : floor G (1/n)) (hn : RealPropagation.RicNonneg G x)
    (hk : 0 < k) (hu : Balanced G u v) (hz : sec G u v = k) :
    R / n ≤ ((n:ℝ)-1) * k := by
  obtain ⟨E,l,he,hl,_,ht⟩ := hn.eigenframe
  have heq := hf.spectrum he hl ht
  rw [hc] at heq
  subst l
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  have hq := hi.at_min h hc hR hu hz
  rw [← value_reaction he,norm_eigen he hl] at hq
  have hd : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hq' : (coordinates G E).reaction z w ≤ 2*k*(R/n) := by
    refine hq.trans_eq ?_
    simp only [tr,Pi.pow_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      finrank_euclideanSpace_fin,nsmul_eq_mul]
    field_simp
  rw [sec_lift] at hz
  have hh := min_sec_bound (frame_bianchi E (Eternal.algebraic _ _))
    (ric_coordinates he hl) ((lift_balanced he _ _).mp hu) hk (h.cone he) hz hq'
  rwa [Fintype.card_fin,finrank_euclideanSpace_fin] at hh

end Deform

end Isotropic

end Paper
end AncientKRF
end
