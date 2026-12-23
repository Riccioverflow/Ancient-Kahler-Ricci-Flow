import FullKRF.UnitaryBasis
import FullKRF.PowerError
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Relative density and the estimate on an oriented complex plane -/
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


/-- Scalar coefficient of the alternating top form in the volume form
of the complex oriented reference metric. -/
def density (k : IsKahler G J) (hd : 2*l = n) (x : M)
    (A : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ) : ℝ :=
  power A l (form_power_frame k x hd).choose

variable (k : IsKahler G J) (hd : 2*l = n) (x : M)
  (A : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ)

theorem density_eq : power A l = density k hd x A • power (form G J x) l := by
  let b := (form_power_frame k x hd).choose
  have he : power (form G J x) l = b.det := by
    have h := (form_power_frame k x hd).choose_spec.2
    rw [(power (form G J x) l).eq_smul_basis_det b,show power (form G J x) l b = 1 from h,one_smul]
  rw [he]
  exact (power A l).eq_smul_basis_det b

theorem density_eval (v : Slot l → TangentSpace (𝓡 n) x) :
    power A l v = density k hd x A * power (form G J x) l v := by
  rw [density_eq k hd x A]
  rfl

theorem density_scale (c : ℝ) :
    density k hd x (c • A) = c^l * density k hd x A :=
  power_scale A c _

theorem density_frame {v : Slot l → TangentSpace (𝓡 n) x} (hv : Unitary G J x v) :
    density k hd x A = power A l v := by
  rw [density_eval k hd x A,(hv.paired k).power_eq_one,mul_one]

theorem density_error {m : ℕ} (hl : l ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (he : ∀ v w, G.inner x v v ≤ 1 → G.inner x w w ≤ 1 →
      |A v w - form G J x v w| ≤ δ) : |density k hd x A - 1| ≤ cost m * δ := by
  obtain ⟨b,hb,hv⟩ := form_power_frame k x hd
  have hu (i) : G.inner x (b i) (b i) = 1 := by rw [hb.onb,ite_eq_left rfl]
  have hΩ (i j) : |form G J x (b i) (b j)| ≤ 1 := by
    apply (Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt G x (J x (b i)) (b j)).trans
    rw [k.orthogonal,hu,hu,Real.sqrt_one,mul_one]
  rw [density_frame k hd x A hb,← hv]
  exact power_error (form G J x) hl A b hδ hδ' hΩ (fun i j => he _ _ (hu i).le (hu j).le)

end FormPower

end Paper
end AncientKRF
end
