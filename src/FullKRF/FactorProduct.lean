import FullKRF.FactorDistance
import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
import DifferentialGeometry.Geometry.Metric.CurveSpeed

/-! # A sharp upper estimate for model distances -/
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
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


namespace RealFactor
variable {k m j l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem compact_curve (x y : A.X) :
    ∃ γ : ℝ → A.X, γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ,ℝ) (𝓡 k) ∞ γ ∧
      ∀ t ∈ Icc (0:ℝ) 1, A.g.inner (γ t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 k) γ t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 k) γ t 1) = A.d x y ^2 := by
  rcases A.dim with h | h
  · let : Subsingleton A.X := singleton_of_dim_zero h
    have hy := Subsingleton.elim y x
    subst y
    refine ⟨fun _ => x,rfl,rfl,contMDiff_const,?_⟩
    intro t _
    simp [mfderiv_const,d,riemannianEDistOf_self]
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let := inducedMetricSpace A.g
  obtain ⟨γ,hx,hy,hg,_,_,_,_,hs⟩ :=
    exists_smooth_geodesic_minimizer_of_isCompact_closedBall A.g
      (fun _ _ => rfl) (isCompact_closedBall x (dist x y + 1)) (by linarith : dist x y < _)
  exact ⟨γ,hx,hy,hg,hs⟩

/-- A constant-speed geodesic paired with a straight segment gives
the sharp upper bound needed to distinguish compact fibers at infinity. -/
theorem D_sq (x y : A.total m) :
    A.D x y ^ 2 ≤ A.d x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2 := by
  obtain ⟨a,p⟩ := x
  obtain ⟨b,q⟩ := y
  obtain ⟨γ,ha,hb,hγ,hs⟩ := A.compact_curve a b
  let w : ℝ → EuclideanSpace ℝ (Fin m) := fun t => t • (q-p) + p
  have hw : ContMDiff 𝓘(ℝ,ℝ) (𝓡 m) ∞ w := by
    apply ContDiff.contMDiff
    unfold w
    fun_prop
  have hw' (t : ℝ) : mfderiv 𝓘(ℝ,ℝ) (𝓡 m) w t 1 = q-p := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ w t 1 = q - p
    rw [fderiv_apply_one_eq_deriv]
    simpa only [one_smul,w] using (((hasDerivAt_id' t).smul_const (q-p)).add_const p).deriv
  let c : ℝ → A.total m := fun t => (γ t,w t)
  have hc : ContMDiff 𝓘(ℝ,ℝ) ((𝓡 k).prod (𝓡 m)) ∞ c := hγ.prodMk hw
  let S := A.d a b ^ 2 + dist p q ^ 2
  have hp : 0 ≤ S := by unfold S; positivity
  have hvel (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      Real.sqrt ((A.bar m).inner (c t)
        (mfderiv 𝓘(ℝ,ℝ) ((𝓡 k).prod (𝓡 m)) c t 1)
        (mfderiv 𝓘(ℝ,ℝ) ((𝓡 k).prod (𝓡 m)) c t 1)) ≤ Real.sqrt S := by
    have h₁ := mfderiv_comp_apply t
      (contMDiff_fst.contMDiffAt.mdifferentiableAt one_ne_zero)
      (hc.contMDiffAt.mdifferentiableAt (by simp)) 1
    have h₂ := mfderiv_comp_apply t
      (contMDiff_snd.contMDiffAt.mdifferentiableAt one_ne_zero)
      (hc.contMDiffAt.mdifferentiableAt (by simp)) 1
    rw [bar,SmoothRiemannianMetric.prod_inner_mfderiv,← h₁,← h₂]
    apply Real.sqrt_le_sqrt
    change A.g.inner (γ t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 k) γ t 1)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 k) γ t 1) +
      euclideanMetric.inner (w t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 m) w t 1)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 m) w t 1) ≤ _
    rw [hs t ⟨ht.1.le,ht.2.le⟩,hw',euclideanMetric_inner]
    change A.d a b ^ 2 + inner ℝ (q - p) (q - p) ≤ S
    rw [real_inner_self_eq_norm_sq]
    unfold S
    rw [dist_comm p q,dist_eq_norm]
  have h := riemannianEDistOf_le_of_curve_speed_bound (A.bar m) zero_le_one
    (hc.of_le (by decide)).contMDiffOn hvel
  rw [show c 0 = (a,p) by simp [c,ha,w],show c 1 = (b,q) by simp [c,hb,w],
    sub_zero,ENNReal.ofReal_one,mul_one] at h
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at ht
  exact (pow_le_pow_left₀ (A.D_nonneg _ _) ht 2).trans_eq (Real.sq_sqrt hp)

end RealFactor

end Paper
end AncientKRF
end
