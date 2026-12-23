import FullKRF.PowerFrame
import KRFRank.PairBasis
import KRFHarnack.Frame

/-! # Complex orthonormal systems of any size up to half the real dimension -/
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
namespace FormPower
omit [SigmaCompactSpace M] [T2Space M]
variable {x : M} {l : ℕ}


/-- The real two-form associated to a Hermitian metric. -/
def form (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M) (x : M) :
    TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ where
  toFun v := (G.inner x (J x v)).toLinearMap
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

theorem form_apply (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M) (x : M)
    (v w : TangentSpace (𝓡 n) x) : form G J x v w = G.inner x (J x v) w := rfl

theorem form_swap (k : IsKahler G J) (v w : TangentSpace (𝓡 n) x) :
    form G J x v w = - form G J x w v := by
  rw [form_apply,Harnack.kahler_skew k,G.symm]
  rfl

theorem orthogonal_next (e : Fin l → TangentSpace (𝓡 n) x)
    (J : TangentJ (𝓡 n) M) (G : SmoothRiemannianMetric (𝓡 n) M) (hd : 2*l < n) :
    ∃ v, G.inner x v v = 1 ∧ ∀ i, G.inner x (e i) v = 0 ∧ G.inner x (e i) (J x v) = 0 := by
  let P := LinearMap.pi (fun i => (G.inner x (e i)).toLinearMap)
  let L := P.prod (P.comp (J x))
  have hi : ¬ Function.Injective L := by
    intro hi
    have hf := LinearMap.finrank_le_finrank_of_injective hi
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤
      Module.finrank ℝ ((Fin l → ℝ) × (Fin l → ℝ)) at hf
    simp [Module.finrank_prod] at hf
    omega
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨v,hv,hne⟩ := hi
  obtain ⟨a,_,ha⟩ := TwoPlanes.unit_scale hne G
  refine ⟨a • v,ha,fun i => ?_⟩
  have h₁ : G.inner x (e i) v = 0 := congrFun (congrArg Prod.fst hv) i
  have h₂ : G.inner x (e i) (J x v) = 0 := congrFun (congrArg Prod.snd hv) i
  simp [h₁,h₂]

theorem half_frame (k : IsKahler G J) (x : M) (hd : 2*l ≤ n) :
    ∃ e : Fin l → TangentSpace (𝓡 n) x, (∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ i j, G.inner x (e i) (J x (e j)) = 0 := by
  induction l with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ l ih =>
    obtain ⟨e,h₁,h₂⟩ := ih (by omega)
    obtain ⟨v,hv,he⟩ := orthogonal_next e J G (by omega)
    have hj : G.inner x v (J x v) = 0 := by
      have h := Harnack.kahler_skew k x v v
      rw [G.symm] at h
      linarith
    have ha (i : Fin l) : G.inner x v (e i) = 0 := (G.symm _ _ _).trans (he i).1
    have hb (i : Fin l) : G.inner x v (J x (e i)) = 0 := by
      rw [G.symm,Harnack.kahler_skew k,(he i).2,neg_zero]
    refine ⟨Fin.cons v e,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [h₁,hv,ha,fun i => (he i).1]
      exact (Fin.succ_ne_zero _).symm
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [h₂,hj,hb,fun i => (he i).2]

end FormPower

end Paper
end AncientKRF
end
