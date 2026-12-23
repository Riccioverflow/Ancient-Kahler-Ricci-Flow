import FullKRF.CoreContinuation
import FullKRF.CoreBarrier

/-! # Uniform estimates at the center of a terminal unit ball -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}
variable {D a r : ℝ} {p x y : M}


namespace UnitFlow

theorem constants (hn : 2 ≤ n) (i : ℕ) :
    ∃ B D : ℝ, 64 ≤ B ∧ 64 * margin n i ^ 2 ≤ B^2 ∧ 0 < D ∧ D ≤ 1 ∧
      64*(n:ℝ)*B*Real.sqrt D ≤ 1/64 := by
  let B := 64 + 8*margin n i
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hB : 64 ≤ B := le_add_of_nonneg_right (by unfold margin; positivity)
  have hK : 64 * margin n i ^ 2 ≤ B^2 := by
    have h₀ : 0 ≤ margin n i := by unfold margin; positivity
    unfold B
    nlinarith
  let d := 1 / (4096*(n:ℝ)*B)
  have hm : 1 ≤ 4096*(n:ℝ)*B := by nlinarith
  have hd : 0 < d := div_pos zero_lt_one (zero_lt_one.trans_le hm)
  have hd' : d ≤ 1 := div_le_self zero_le_one hm
  refine ⟨B,d^2,hB,hK,sq_pos_of_pos hd,by nlinarith,?_⟩
  rw [Real.sqrt_sq hd.le]
  unfold d
  have h₁ : 0 < (n:ℝ) := by linarith
  have h₂ : 0 < B := by linarith
  apply le_of_eq
  field_simp
  ring

/-- Constants are chosen uniformly over the manifolds. The slab may be
incomplete and has just one compact terminal ball with a lower volume bound. -/
theorem estimate (hd : n = 2*m) (hn : 2 ≤ n) (hκ : 0 < κ) :
    ∃ D C : ℝ, 0 < D ∧ D ≤ 1 ∧ 0 < C ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        [IsManifold (𝓡 n) ∞ X] [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
        (S : SolutionFamily (I := 𝓡 n) (M := X)) (J : TangentJ (𝓡 n) X) (p : X),
        UnitFlow S J p D κ → ∀ t ∈ Icc (-D/2) 0, S.scalar t p ≤ C := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨i,hi⟩ := GrowthCylinder.obstruction.{u} hd (by positivity : 0 < κ / 8^n)
  obtain ⟨B,D,hB,hK,hD,hD',hcost⟩ := constants hn i
  have hp : 0 < B := by linarith
  refine ⟨D,2*B^2/D,hD,hD',by positivity,?_⟩
  intro X _ _ _ _ _ _ U I x h t ht
  have hcore := h.continuation (fun _ ha hh _ hy => h.improve hn hi hB hK hcost ha hh hy)
  have h₀ : capDist U x t x ≤ 1/4 := by
    rw [capDist,riemannianEDistOf_self,min_eq_left zero_le,ENNReal.toReal_zero]
    norm_num
  have hh := (h.typeI hn hi le_rfl hcore (b := t) ⟨by linarith [ht.1],ht.2⟩ h₀).trans hK
  rcases le_total (U.scalar t x) 0 with he|he
  · exact he.trans (by positivity)
  rw [le_div_iff₀ hD]
  nlinarith [mul_le_mul_of_nonneg_right ht.1 he]

end UnitFlow

end Paper
end AncientKRF
end
