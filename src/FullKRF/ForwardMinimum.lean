import FullKRF.ForwardFrame
import FullKRF.ForwardMaximum
import FullKRF.PicEndpoint

/-! # A minimum eigenvector attaining the same Ricci test maximum -/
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
local notation "Idn" => Fin rnk
local notation "Rₓ" => metricScalarAt G x


theorem rho_le (hn : RealPropagation.RicNonneg G x) (hu : mag G u = 1) :
    rho G u ≤ Rₓ := by
  have hh := add_le_add (hn.diag u.1) (hn.diag u.2)
  rw [← mul_add,show G.inner x u.1 u.1 + G.inner x u.2 u.2 = 1 from hu,mul_one] at hh
  exact hh

theorem pinch_cap (hp : PIC2 (paperRm G x)) (hs : 0 < s)
    (h : accepts orthoPair G u v) : upper G 1 s (-s^2) u v ≤ 2*s*Rₓ := by
  have hn : RealPropagation.RicNonneg G x := hp.ricci x
  rw [pinch_upper,pinch]
  linarith only [mul_le_mul_of_nonneg_left
    (add_le_add (rho_le hn h.1) (rho_le hn h.2.1)) hs.le,
    mul_nonneg (sq_nonneg s) hn.scalar,sec_nonneg hp u v]

theorem floor_cap (hn : RealPropagation.RicNonneg G x) (s : ℝ) :
    upper G 0 (-1) (2*s) u v ≤ 2*s*Rₓ := by
  have hh (w : Cx) : 0 ≤ rho G w := by
    simpa only [rho,metricRicciAt_apply_eq_ricciTensor] using add_nonneg (hn w.1) (hn w.2)
  unfold upper
  linarith only [hh u,hh v]

namespace Spectral
variable (A : Spectral G x)
local notation "p" => (fun i : Idn => (A.E i,(0 : Tx)))

theorem eigen_pair (i : Idn) : accepts unitPair G (p i) (p i) := by
  simp [accepts,unitPair,mag,A.orth]

theorem eigen_test (s : ℝ) (i : Idn) :
    upper G 0 (-1) (2*s) (p i) (p i) = 2*((s - A.normalized.l i) * Rₓ) := by
  rw [sub_mul,A.eigen_value]
  simp [upper,rho,eigen_ric A.orth A.eigen]
  ring

theorem lower_rho (i : Idn) (hi : ∀ j, A.l i ≤ A.l j)
    (hu : mag G u = 1) : A.l i ≤ rho G u := by
  have ht := A.pos
  have hv (w : Tx) : A.l i * G.inner x w w ≤ ricciTensor G x w w := by
    have hh := of_eigen_floor (r := A.l i / (Rₓ)) A.orth A.eigen
      (by rw [div_mul_cancel₀ _ ht.ne']; exact hi) w
    rwa [div_mul_cancel₀ _ ht.ne'] at hh
  have hh := add_le_add (hv u.1) (hv u.2)
  rw [← mul_add,show G.inner x u.1 u.1 + G.inner x u.2 u.2 = 1 from hu,mul_one] at hh
  exact hh

theorem eigen_maximum [NeZero n] (h : accepts unitPair G u v)
    (hb : BoundedBy unitPair G 0 (-1) (2*s) (upper G 0 (-1) (2*s) u v)) :
    ∃ i, upper G 0 (-1) (2*s) (p i) (p i) = upper G 0 (-1) (2*s) u v := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ A.l Finset.univ_nonempty
  have he (j) := hi j (Finset.mem_univ _)
  refine ⟨i,(hb x _ _ (A.eigen_pair i)).antisymm ?_⟩
  rw [A.eigen_test,sub_mul,A.eigen_value]
  unfold upper
  linarith only [A.lower_rho i he h.1,A.lower_rho i he h.2]

end Spectral
end Deform
end Isotropic

end Paper
end AncientKRF
end
