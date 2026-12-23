import FullKRF.MeanODE
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.MeanCurvature

/-! # Jacobian comparison with a bounded radial derivative
The radial frame calculations are adapted from DifferentialGeometry,
Geometry/Comparison/Volume/Bishop/MeanCurvature and JacobiRiccati/Local
(Apache-2.0). The estimate retains the Ricci term and uses the potential.
-/

noncomputable section
open Filter Set Bundle Manifold
open scoped ContDiff Manifold Matrix Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace AncientKRF.Paper
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem trace_est {d m A : ℝ} (hd : 0 < d) (h : m^2 ≤ d*A) (s : ℝ) :
    2*s*m - s^2*A ≤ d := by
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [sq_nonneg (s*m-d),mul_le_mul_of_nonneg_left h (sq_nonneg s)]

theorem radial_density
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (hu : u ≠ 0)
    (v : ι → E) (hv : LinearIndependent ℝ v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (L : ℝ) (hd : 0 < Module.finrank ℝ E - 1)
    (hdom : ∀ t ∈ Ioo (0 : ℝ) L,
      (show TangentSpace I p from t • u) ∈ Exponential.expDomain (I := I) g p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) L,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun x : E => Exponential.expMap (I := I) g p (show TangentSpace I p from x)) (t • u)))
    (w : ℝ → ℝ) (K : ℝ)
    (hw : ∀ t ∈ Ioo 0 L, |w t| ≤ K ∧ ∃ z : ℝ, HasDerivAt w z t ∧
      let γ := Exponential.radialCurve (I := I) g p u
      0 ≤ ricciTensor g (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) + z) :
    ∀ t ∈ Ioo 0 L,
      Gram.curveDensity (I := I) g (Exponential.radialCurve (I := I) g p u)
        (fun i => Exponential.Variation.radialJacobiField (I := I) g p u (v i)) t ≤
      (Gram.curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 * Real.exp (2*K*t)) *
        HyperbolicModel.hyperbolicDensity 0 (Module.finrank ℝ E - 1) t := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let γ := Exponential.radialCurve (I := I) g p u
  let V : ι → ∀ t, TangentSpace I (γ t) := fun i => Exponential.Variation.radialJacobiField (I := I) g p u (v i)
  let a : ℝ := Real.sqrt (g.inner p u u)
  have ha : 0 < a := Real.sqrt_pos.mpr (g.pos p u hu)
  have hγ t (ht : t ∈ Ioo (0 : ℝ) L) : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
    ((Exponential.Smoothness.contMDiffAt_expMap (I := I) g p (hdom t ht)).comp t
      (contMDiff_id.smul (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun _ : ℝ => u))).contMDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hspeed t (ht : t ∈ Ioo (0 : ℝ) L) :
      g.inner (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) = a ^ 2 :=
    (Exponential.GaussLemma.inner_curveVelocity_expMap_smul (I := I) g p u (hdom t ht)).trans
      (Real.sq_sqrt (g.pos p u hu).le).symm
  have hVperp t (ht : t ∈ Ioo (0 : ℝ) L) i :
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
    have h := Exponential.Variation.inner_curveVelocity_radialJacobiField (I := I) g p u (v i) (hdom t ht)
    dsimp only at h
    rw [hperp i, mul_zero] at h
    exact h
  have hDVperp t (ht : t ∈ Ioo (0 : ℝ) L) i :
      g.inner (γ t) (curveVelocity (I := I) γ t) (covDerivAlong (I := I) g γ (V i) t) = 0 :=
    (Exponential.Variation.inner_curveVelocity_covDerivAlong_radialJacobiField (I := I) g p u (v i)
      (hdom t ht)).trans (hperp i)
  have hVdiff t (ht : t ∈ Ioo (0 : ℝ) L) i :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t :=
    Exponential.Variation.differentiableAt_chartRep_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hDVdiff t (ht : t ∈ Ioo (0 : ℝ) L) i :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (covDerivAlong (I := I) g γ (V i)) t) t :=
    Exponential.Variation.differentiableAt_chartRep_covDerivAlong_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hLI t (ht : t ∈ Ioo (0 : ℝ) L) : LinearIndependent ℝ (fun i => V i t) :=
    Exponential.Variation.linearIndependent_radialJacobiField (I := I) g p u hv ht.1.ne' (hdom t ht) (hinj t ht)
  have hW t (ht : t ∈ Ioo (0 : ℝ) L) i j :
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 :=
    Exponential.Variation.jacobiWronskian_radialJacobiField_eq_zero (I := I) g p u (v i) (v j) (hdom t ht)
  have hJ t (ht : t ∈ Ioo (0 : ℝ) L) i : IsJacobiAt (I := I) g γ (V i) t :=
    Exponential.Variation.isJacobiAt_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  let d := Module.finrank ℝ E - 1
  let m := curveMean (I := I) g γ V
  have hd' : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hm (t : ℝ) (ht : t ∈ Ioo 0 L) : m t ≤ (d:ℝ)/t + 2*K := by
    have hbound : m t - w t - K ≤ (d:ℝ)/t := by
      apply mean_from_slope (m := fun r => m r - w r - K) _ ht
      intro r hr
      let y := curveVelocity (I := I) γ r
      have hy : 0 < g.inner (γ r) y y := by
        unfold y
        rw [hspeed r hr]
        positivity
      obtain ⟨e,he,hpe⟩ := Comparison.Variation.PerpendicularFrame.exists_perp_pos
        (I := I) g (γ r) y hy
      have hmean := hasDerivAt_mean_perp (I := I) (n := 1) le_rfl g γ V r y hcard hy
        (hVperp r hr) (hDVperp r hr) (hγ r hr) (hVdiff r hr) (hDVdiff r hr) (hLI r hr)
        (hW r hr) (hJ r hr)
      have heq := curvTrace_eq_ricci (I := I) g γ V r y rfl hcard hy
        (hVperp r hr) (hLI r hr) e he hpe
      have hshape := mean_sq_le_shape (I := I) g γ V r y hcard hy (hVperp r hr)
        (hDVperp r hr) (hLI r hr) (hW r hr) e he hpe
      obtain ⟨hb,z,hz,hRic⟩ := hw r hr
      rw [heq] at hmean
      refine ⟨_,(hmean.sub hz).sub_const K,?_⟩
      intro s hs
      have hh : m r ^ 2 ≤ (d:ℝ) * Matrix.trace (curveShape (I := I) g γ V r ^ 2) := by
        simpa only [mul_comm,d,m] using hshape
      change 0 ≤ ricciTensor g (γ r) y y + z at hRic
      nlinarith only [trace_est hd' hh s, mul_nonneg (sq_nonneg s) hRic,
        mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hs]
    linarith only [hbound,(abs_le.mp (hw t ht).1).2]
  let R := fun t => Gram.curveDensity (I := I) g γ V t /
    HyperbolicModel.hyperbolicDensity 0 d t
  let D := Gram.curveDensity (I := I) g (fun _ : ℝ => p)
    (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0
  have hlim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    simpa only [hcard] using!
      (JacobiRiccati.tendsto_curveDensity_radialJacobiField_div_hyperbolicDensity
        (I := I) g p u v 0)
  intro t ht
  apply (div_le_iff₀ (hyperbolicDensity_pos (le_refl (0:ℝ)) ht.1)).mp
  apply ratio_bound (R := R) (m := fun r => m r - HyperbolicModel.hyperbolicMeanCurv 0 d r)
    (K := 2*K) _ hlim ht
  intro r hr
  refine ⟨hasDerivAt_denRatio (I := I) (n := 1) le_rfl g γ V 0 r d le_rfl hr.1 (hγ r hr)
    (hVdiff r hr) (curveGram_det_pos (I := I) g γ V r (hLI r hr)) (hW r hr),
    (div_pos (curveDensity_pos (I := I) g γ V r (hLI r hr))
      (hyperbolicDensity_pos le_rfl hr.1)).le,?_⟩
  simp only [HyperbolicModel.hyperbolicMeanCurv,HyperbolicModel.hyperbolicSnDeriv,
    HyperbolicModel.hyperbolicSn,ite_true,mul_one]
  linarith only [hm r hr]

end AncientKRF.Paper
end
