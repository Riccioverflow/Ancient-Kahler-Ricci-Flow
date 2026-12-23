import FullKRF.FormAlong
import FullKRF.PowerDensity

/-! # Continuity of the coefficient with respect to complex volume -/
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


variable {l : ℕ}
omit [SigmaCompactSpace M]

abbrev Forms (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :=
  ∀ x : M, TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ

omit [T2Space M] in
def Regular (A : Forms n M) : Prop :=
  ∀ u v : SmoothField (𝓡 n) M, Continuous (fun x => A x (u x) (v x))

omit [T2Space M] in
theorem Regular.power_continuous {A : Forms n M} (h : Regular A)
    (v : Slot l → SmoothField (𝓡 n) M) :
    Continuous (fun x => power (A x) l (fun i => v i x)) := by
  simp only [power_eval,pairs,Function.comp_apply]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  exact continuous_finsetProd (f := fun i x => A x (v (σ (i,false)) x) (v (σ (i,true)) x))
    Finset.univ (fun i _ => h _ _)

theorem form_regular (k : IsKahler G J) : Regular (form G J) := by
  intro u v
  exact form_along k (f := id) (v := u) (w := v) continuous_id
    u.contMDiff.continuous v.contMDiff.continuous

/-- Only a frame at x is chosen. The coefficient near x is a quotient
of continuous functions with nonvanishing denominator there. -/
theorem density_continuous (k : IsKahler G J) (hd : 2*l = n)
    {A : Forms n M} (hA : Regular A) :
    Continuous (fun x => density k hd x (A x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨b,_,hb⟩ := form_power_frame k x hd
  choose v hv using fun i => ContMDiffSection.exists_eq_at (I := 𝓡 n)
    (F := EuclideanSpace ℝ (Fin n))
    (V := (TangentSpace (𝓡 n) : M → Type _)) (n := (⊤ : ℕ∞)) x (b i)
  let D (y : M) := power (form G J y) l (fun i => v i y)
  have hD : Continuous D := (form_regular k).power_continuous v
  have hne : D x ≠ 0 := by
    unfold D
    rw [show (fun i => v i x) = ⇑b from funext hv,hb]
    exact one_ne_zero
  apply ((hA.power_continuous v).continuousAt.div hD.continuousAt hne).congr
  filter_upwards [hD.continuousAt.eventually_ne hne] with y hy
  exact (div_eq_iff hy).mpr (density_eval k hd y (A y) _)

end FormPower

end Paper
end AncientKRF
end
