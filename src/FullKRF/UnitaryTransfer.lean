import FullKRF.PowerPullback
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity.LinearChange

/-! # The signed Jacobian in unitary bases -/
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

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}

open DifferentialGeometry.Analysis.Integration.Measure
variable {e : M ≃ₘ⟮𝓡 n, 𝓡 d⟯ N}


omit [T2Space N] [T2Space M] [SigmaCompactSpace M] in
theorem unitary_transfer (k : IsKahler G J) (h : IsKahler H K)
    (hn : 2*l = n) (hd : 2*l = d) (x : M) (y : N) :
    ∃ T : TangentSpace (𝓡 d) y →ₗ[ℝ] TangentSpace (𝓡 n) x,
      (∀ v w, H.inner y v w = G.inner x (T v) (T w)) ∧
      ∀ v, power (form H K y) l v = power (form G J x) l (T ∘ v) := by
  obtain ⟨a,ha,va⟩ := form_power_frame k x hn
  obtain ⟨b,hb,vb⟩ := form_power_frame h y hd
  let T := (b.equiv a (Equiv.refl _)).toLinearMap
  have ht (i) : T (b i) = a i := by simp [T]
  refine ⟨T,?_,?_⟩
  · let A := (H.inner y).toBilinForm
    let B := ((G.inner x).toBilinForm).comp T T
    have he : A = B := by
      apply b.ext
      intro i
      apply b.ext
      intro j
      change H.inner y (b i) (b j) = G.inner x (T (b i)) (T (b j))
      rw [ht,ht,ha.onb,hb.onb]
    intro v w
    change A v w = B v w
    rw [he]
  have ht' : T ∘ b = ⇑a := funext ht
  have he : power (form H K y) l = (power (form G J x) l).compLinearMap T := by
    rw [(power (form H K y) l).eq_smul_basis_det b,
      ((power (form G J x) l).compLinearMap T).eq_smul_basis_det b]
    change _ = power (form G J x) l (T ∘ b) • b.det
    rw [ht',va,vb]
  rw [he]
  exact fun _ => rfl

omit [T2Space N] [SigmaCompactSpace M] in
theorem density_as_det (k : IsKahler G J) (h : IsKahler H K)
    (hn : 2*l = n) (hd : 2*l = d) (e : M ≃ₘ⟮𝓡 n, 𝓡 d⟯ N) (x : M) :
    ∃ L : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x,
      (∀ v w, (pullbackMetricCross H e).inner x v w = G.inner x (L v) (L w)) ∧
      density k hn x (pull (n := n) H K e x) = LinearMap.det L := by
  obtain ⟨T,hT,hv⟩ := unitary_transfer k h hn hd x (e x)
  let D := (mfderiv (𝓡 n) (𝓡 d) e x).toLinearMap
  refine ⟨T.comp D,?_,?_⟩
  · intro v w
    rw [pullbackMetricCross_inner,hT]
    rfl
  obtain ⟨a,ha,va⟩ := form_power_frame k x hn
  have he : power (form G J x) l = a.det := by
    rw [(power (form G J x) l).eq_smul_basis_det a,va,one_smul]
  rw [density_frame k hn x _ ha,pull,power_pull,hv,he]
  change a.det ((T.comp D) ∘ a) = _
  rw [a.det_comp,a.det_self,mul_one]

end FormPower

end Paper
end AncientKRF
end
