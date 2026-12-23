import FullKRF.RadialDensity
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Exponential

/-! # Radial density at the endpoint
Adapted from DifferentialGeometry, Comparison/Volume/Bishop/Exponential
(Apache-2.0), with radial Ricci bounded from below by a second derivative.
-/
noncomputable section
open Filter Set Bundle Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
namespace AncientKRF.Paper
set_option maxHeartbeats 1900000

open DifferentialGeometry.Geometry.Exponential DifferentialGeometry.Geometry.Connection.ParallelTransport DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem jacobian_bound
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (K : ℝ) (hK : 0 ≤ K)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) (t • x)))
    (W : ℝ → ℝ)
    (hw : ∀ t ∈ Ioo 0 1, |W t| ≤ K ∧ ∃ z : ℝ, HasDerivAt W z t ∧
      let γ := radialCurve (I := I) g p x
      0 ≤ ricciTensor g (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) + z) :
    paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) x ≤
      paramDensity (I := I) g
          (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0 *
        Real.exp (2*K) := by
  classical
  by_cases hx0 : x = 0
  · subst x
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp (by positivity))
  obtain ⟨w₀, hON₀, hperp₀⟩ := Comparison.Variation.PerpendicularFrame.exists_perp_pos (I := I) g p x (g.pos p x hx0)
  let w : Fin (Module.finrank ℝ E - 1) → E := fun i => w₀ i
  have hON i j : g.inner p (w i) (w j) = if i = j then 1 else 0 := hON₀ i j
  have hperp i : g.inner p x (w i) = 0 := (g.symm p x (w i)).trans (hperp₀ i)
  have hLI : LinearIndependent ℝ (fun i => (w i : E)) := by
    let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
    let Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      (ContinuousLinearMap.coeLM ℝ).comp G.toLinearMap
    apply LinearMap.linearIndependent_of_isOrthoᵢ (B := Q)
    · rw [LinearMap.isOrthoᵢ_def]
      intro i j hij
      change g.inner p (w i) (w j) = 0
      rw [hON, ite_eq_right hij]
    · intro i
      change g.inner p (w i) (w i) ≠ 0
      rw [hON, ite_eq_left rfl]
      exact one_ne_zero
  have hdom t (ht : t ∈ Ioo (0 : ℝ) 1) :
      (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p :=
    smul_mem_expDomain hx ⟨ht.1.le, ht.2.le⟩
  let γ := radialCurve (I := I) g p x
  let V := fun i => Variation.radialJacobiField (I := I) g p x (w i)
  have hG0 : Comparison.Variation.Jacobi.Gram.curveGram (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from w i) 0 = 1 := by
    ext i j
    exact hON i j
  have hD0 : Comparison.Variation.Jacobi.Gram.curveDensity (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from w i) 0 = 1 := by
    unfold Comparison.Variation.Jacobi.Gram.curveDensity
    rw [hG0, Matrix.det_one, Real.sqrt_one]
  have hx1 : (show TangentSpace I p from (1 : ℝ) • x) ∈ expDomain (I := I) g p := by
    simpa only [one_smul] using! hx
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ 1 :=
    ((Smoothness.contMDiffAt_expMap (I := I) g p hx1).comp 1
      (contMDiff_id.smul (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun _ : ℝ => x))).contMDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hVdiff i : DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) 1) 1 :=
    Variation.differentiableAt_chartRep_radialJacobiField (I := I) g p x (w i)
      hx1
  have hDcont := Comparison.Variation.Jacobi.curveDensity_cont (I := I) (n := 1) le_rfl g γ V 1 hγ hVdiff
  have hendpoint : Comparison.Variation.Jacobi.Gram.curveDensity (I := I) g γ V 1 ≤ Real.exp (2*K) := by
    by_cases hd : 0 < Module.finrank ℝ E - 1
    · have hbound := radial_density (I := I) g p x hx0 (fun i => (w i : E)) hLI hperp
        (Fintype.card_fin _) 1 hd hdom hinj W K hw
      simp only [hD0,one_mul,HyperbolicModel.hyperbolicDensity,HyperbolicModel.hyperbolicSn,
        ite_true] at hbound
      let H := fun t : ℝ => Real.exp (2*K*t)*t^(Module.finrank ℝ E - 1)
      have hlim : Tendsto H (𝓝[<] (1:ℝ)) (𝓝 (Real.exp (2*K))) := by
        have he : H 1 = Real.exp (2*K) := by simp [H]
        rw [← he]
        exact (show Continuous H by unfold H; fun_prop).continuousWithinAt
      apply le_of_tendsto_of_tendsto
        (hDcont.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from inf_le_left)) hlim
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht using hbound t ht
    · have hG : Comparison.Variation.Jacobi.Gram.curveGram (I := I) g γ V 1 = 1 := by
        ext i
        have : Module.finrank ℝ E - 1 = 0 := Nat.eq_zero_of_not_pos hd
        exact isEmptyElim (this ▸ i)
      unfold Comparison.Variation.Jacobi.Gram.curveDensity
      rw [hG,Matrix.det_one,Real.sqrt_one]
      exact Real.one_le_exp (by positivity)
  rw [paramDensity_expMap_eq_mul_curveDensity_of_orthonormal
    (I := I) g p x hx (fun i => (w i : E)) hON hperp]
  exact mul_le_mul_of_nonneg_left hendpoint (Real.sqrt_nonneg _)

end AncientKRF.Paper
end
