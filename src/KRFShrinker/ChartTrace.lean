/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowHeatTest.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.Pullback

noncomputable section
namespace AncientKRF.Reduced
open Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 1500000

open DifferentialGeometry.RicciFlow.Entropy

private theorem linear_heat_operator_convergence
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    {l : Filter ι} {U : Set (ℝ × E)} (hU : ∀ z ∈ U, z.1 ≠ 0) (b : κ → E) (d : ℝ)
    {A : ι → (ℝ × E) → κ → κ → ℝ} {a : (ℝ × E) → κ → κ → ℝ}
    {B : ι → (ℝ × E) → κ → κ → κ → ℝ} {beta : (ℝ × E) → κ → κ → κ → ℝ}
    (hA : ∀ i j, TendstoLocallyUniformlyOn (fun n x => A n x i j) (fun x => a x i j) l U)
    (hB : ∀ i j k, TendstoLocallyUniformlyOn (fun n x => B n x i j k) (fun x => beta x i j k) l U)
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (hb : ∀ i j k, ContinuousOn (fun x => beta x i j k) U) :
    ContinuousOn
      (fun z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) =>
        (d / 2 - z.2.1) / z.1.1 - z.2.2.1 (1, 0) -
          ∑ i, ∑ j, a z.1 i j * (z.2.2.2 (0, b i) (0, b j) -
            ∑ k, beta z.1 i j k * z.2.2.1 (0, b k))) (U ×ˢ univ) ∧
    TendstoLocallyUniformlyOn
      (fun n (z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)) =>
        (d / 2 - z.2.1) / z.1.1 - z.2.2.1 (1, 0) -
          ∑ i, ∑ j, A n z.1 i j * (z.2.2.2 (0, b i) (0, b j) -
            ∑ k, B n z.1 i j k * z.2.2.1 (0, b k)))
      (fun z => (d / 2 - z.2.1) / z.1.1 - z.2.2.1 (1, 0) -
        ∑ i, ∑ j, a z.1 i j * (z.2.2.2 (0, b i) (0, b j) -
          ∑ k, beta z.1 i j k * z.2.2.1 (0, b k))) l (U ×ˢ univ) := by
  let _ : NormedAddCommGroup ((ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ ((ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let Z := (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
  have hAA : TendstoLocallyUniformlyOn A a l U :=
    tendstoLocallyUniformlyOn_pi.mpr fun i => tendstoLocallyUniformlyOn_pi.mpr (hA i)
  have hBB : TendstoLocallyUniformlyOn B beta l U :=
    tendstoLocallyUniformlyOn_pi.mpr fun i => tendstoLocallyUniformlyOn_pi.mpr fun j => tendstoLocallyUniformlyOn_pi.mpr (hB i j)
  have haa : ContinuousOn a U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr (ha i)
  have hbb : ContinuousOn beta U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => continuousOn_pi.mpr (hb i j)
  have hAZ : TendstoLocallyUniformlyOn (fun n (z : Z) => A n z.1) (fun z => a z.1)
      l (U ×ˢ univ) := hAA.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hBZ : TendstoLocallyUniformlyOn (fun n (z : Z) => B n z.1) (fun z => beta z.1)
      l (U ×ˢ univ) := hBB.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hId : TendstoLocallyUniformlyOn (fun _ : ι => (id : Z → Z)) id l (U ×ˢ univ) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    intro V hV
    exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV
  let H : ((κ → κ → ℝ) × (κ → κ → κ → ℝ)) × Z → ℝ := fun w =>
    (d / 2 - w.2.2.1) / w.2.1.1 - w.2.2.2.1 (1, 0) -
      ∑ i, ∑ j, w.1.1 i j * (w.2.2.2.2 (0, b i) (0, b j) -
        ∑ k, w.1.2 i j k * w.2.2.2.1 (0, b k))
  have hcoeff : ContinuousOn (fun z : Z => ((a z.1, beta z.1), z)) (U ×ˢ univ) :=
    ((haa.comp continuous_fst.continuousOn Set.mapsTo_fst_prod).prodMk
      (hbb.comp continuous_fst.continuousOn Set.mapsTo_fst_prod)).prodMk continuousOn_id
  have hH (z : Z) (hz : z ∈ U ×ˢ univ) : ContinuousAt H ((a z.1, beta z.1), z) := by
    have ht := hU z.1 hz.1
    dsimp only [H, Z]
    fun_prop (disch := exact ht)
  exact ⟨fun z hz => (hH z hz).comp_continuousWithinAt
      (f := fun y : Z => ((a y.1, beta y.1), y)) (hcoeff z hz),
    ((hAZ.prodMk hBZ).prodMk hId).comp_of_continuousAt hcoeff hH⟩

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N] [BoundarylessManifold I N]
  (F : AncientFlow I N) {J₀ : TangentJ I N} {κ b T : ℝ}
  [ConnectedSpace N] [NeZero (Module.finrank ℝ E)]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

private theorem redLength_heat_lower_test_in_chart
    (hF : F.KappaSolution J₀ κ) (hi : F.IsTypeI)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (a : M) (hxa : x ∈ (chartAt H' a).source)
    (phi : ℝ × E' → ℝ) (hphi : ContDiffAt ℝ 2 phi (theta, extChartAt J a x))
    (htest : IsLocalMin (fun z : ℝ × E' =>
      redLength F.S 0 p (Φ ((extChartAt J a).symm z.2)) (c * z.1) - phi z)
      (theta, extChartAt J a x)) :
    fderiv ℝ phi (theta, extChartAt J a x) (1, 0) +
      ∑ i : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) g a i j (extChartAt J a x) *
          (fderiv ℝ (fderiv ℝ phi) (theta, extChartAt J a x) (0, chartModelBasis E' i) (0, chartModelBasis E' j) -
            ∑ k : Fin (Module.finrank ℝ E'), DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) g a i j k (extChartAt J a x) *
              fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' k)) ≤
      ((Module.finrank ℝ E' : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta := by
  have hxs : x ∈ (extChartAt J a).source := by
    simpa only [extChartAt_source] using hxa
  have hchart : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × E') 2
      (fun z : ℝ × M => (z.1, extChartAt J a z.2)) (theta, x) :=
    (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,
      (contMDiffAt_extChartAt' hxa).comp (theta, x) (f := Prod.snd) contMDiffAt_snd⟩
  have hphiM : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) 2
      (fun z : ℝ × M => phi (z.1, extChartAt J a z.2)) (theta, x) :=
    hphi.contMDiffAt.comp (theta, x) hchart
  have htestM : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi (z.1, extChartAt J a z.2)) (theta, x) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (theta, x), z.2 ∈ (extChartAt J a).source :=
      continuous_snd.continuousAt.tendsto.eventually (by
        change (extChartAt J a).source ∈ 𝓝 x
        simpa only [extChartAt_source] using (chartAt H' a).open_source.mem_nhds hxa)
    filter_upwards [hchart.continuousAt.tendsto.eventually htest, hsrc] with z hz hzs
    simpa only [(extChartAt J a).left_inv hzs, (extChartAt J a).left_inv hxs] using hz
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w) := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact hg y hy
  have hh := trace_lower_test_pullback
    F hF hi p Φ (hU hx) hc htheta g hlocal (fun z => phi (z.1, extChartAt J a z.2)) hphiM htestM
  have ht := (hphi.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt theta
    ((hasDerivAt_id theta).prodMk (hasDerivAt_const theta (extChartAt J a x)))
  have hdt : deriv (fun t => phi (t, extChartAt J a x)) theta =
      fderiv ℝ phi (theta, extChartAt J a x) (1, 0) := by
    simpa only [Function.comp_def, id_eq] using ht.deriv
  rwa [hdt, laplacian_time_slice_comp_extChartAt g a hxa phi hphi] at hh

theorem trace_chart_limit
    (hF : F.KappaSolution J₀ κ) (hi : F.IsTypeI) (p : N)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (Phi : ℕ → PartialDiffeomorph J I M N ∞) (a : M)
    {V : Set (ℝ × E')} (hV : IsOpen V)
    (hVdomain : V ⊆ Ioi 0 ×ˢ (extChartAt J a).target)
    (G : ℕ → ℝ → SmoothRiemannianMetric J M) (g : ℝ → SmoothRiemannianMetric J M)
    (hG : ∀ᶠ n in atTop, ∃ U : TopologicalSpace.Opens M,
      (extChartAt J a).symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set M) ⊆ (Phi n).source ∧
      ∀ theta : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace J x,
        (G n theta).inner x v w = (c n)⁻¹ * (F.S.metric (-(c n * theta))).inner (Phi n x)
          (mfderiv J I (Phi n) x v) (mfderiv J I (Phi n) x w))
    (hA : ∀ i j : Fin (Module.finrank ℝ E'), TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => chartInvGramOnE (I := J) (G n z.1) a i j z.2)
      (fun z => chartInvGramOnE (I := J) (g z.1) a i j z.2) atTop V)
    (hB : ∀ i j k : Fin (Module.finrank ℝ E'), TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (G n z.1) a i j k z.2)
      (fun z => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (g z.1) a i j k z.2) atTop V)
    (ha : ∀ i j : Fin (Module.finrank ℝ E'), ContinuousOn
      (fun z : ℝ × E' => chartInvGramOnE (I := J) (g z.1) a i j z.2) V)
    (hb : ∀ i j k : Fin (Module.finrank ℝ E'), ContinuousOn
      (fun z : ℝ × E' => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (g z.1) a i j k z.2) V)
    (ell : ℝ × E' → ℝ)
    (hell : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1))
      ell atTop V) :
    ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 2 phi z →
      IsLocalMin (fun y => ell y - phi y) z →
        fderiv ℝ phi z (1, 0) +
          ∑ i : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
            chartInvGramOnE (I := J) (g z.1) a i j z.2 *
              (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E' i) (0, chartModelBasis E' j) -
                ∑ k : Fin (Module.finrank ℝ E'), DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (g z.1) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E' k)) ≤
          ((Module.finrank ℝ E' : ℝ) / 2 - ell z) / z.1 := by
  let H := fun (g : ℝ → SmoothRiemannianMetric J M) (z : ℝ × E') (r : ℝ)
      (P : (ℝ × E') →L[ℝ] ℝ) (A : (ℝ × E') →L[ℝ] (ℝ × E') →L[ℝ] ℝ) =>
    ((Module.finrank ℝ E' : ℝ) / 2 - r) / z.1 - P (1, 0) -
      ∑ i : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) (g z.1) a i j z.2 *
          (A (0, chartModelBasis E' i) (0, chartModelBasis E' j) -
            ∑ k : Fin (Module.finrank ℝ E'), DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := J) (g z.1) a i j k z.2 * P (0, chartModelBasis E' k))
  let f (n : ℕ) (z : ℝ × E') := redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1)
  obtain ⟨hH, hHconv⟩ := linear_heat_operator_convergence
    (fun z hz => (hVdomain hz).1.ne') (chartModelBasis E') (Module.finrank ℝ E') hA hB ha hb
  have hcont : ∀ᶠ n in atTop, ContinuousOn (f n) V := by
    filter_upwards [hG] with n hn
    obtain ⟨U, himage, hsource, _⟩ := hn
    intro z hz
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hsp : ContinuousAt (fun y : E' => Phi n ((extChartAt J a).symm y)) z.2 :=
      ((Phi n).mdifferentiableAt (by simp) (hsource hxU)).continuousAt.comp
        (continuousAt_extChartAt_symm'' (hVdomain hz).2)
    have hmap : ContinuousAt (fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) z :=
      (continuous_const.mul continuous_fst).continuousAt.prodMk
        (hsp.comp continuous_snd.continuousAt)
    have hp : (c n * z.1, Phi n ((extChartAt J a).symm z.2)) ∈ Ioi 0 ×ˢ univ :=
      ⟨mul_pos (hc n) (hVdomain hz).1, mem_univ _⟩
    exact (((length_continuous hF hi p (b := 0) le_rfl).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).comp
        (f := fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) hmap).continuousWithinAt
  have htests : ∀ᶠ n in atTop, ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 2 phi z →
      IsLocalMin (fun y => f n y - phi y) z →
        0 ≤ H (G n) z (f n z) (fderiv ℝ phi z) (fderiv ℝ (fderiv ℝ phi) z) := by
    filter_upwards [hG] with n hn
    obtain ⟨U, himage, hsource, hinner⟩ := hn
    intro z hz phi hphi hmin
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hxs : (extChartAt J a).symm z.2 ∈ (chartAt H' a).source := by
      simpa only [extChartAt_source] using (extChartAt J a).map_target (hVdomain hz).2
    have hright : extChartAt J a ((extChartAt J a).symm z.2) = z.2 :=
      (extChartAt J a).right_inv (hVdomain hz).2
    have hpd : ContDiffAt ℝ 2 phi (z.1, extChartAt J a ((extChartAt J a).symm z.2)) := by
      simpa only [hright, Prod.eta] using hphi
    have hm : IsLocalMin (fun y : ℝ × E' => f n y - phi y)
        (z.1, extChartAt J a ((extChartAt J a).symm z.2)) := by simpa only [hright, Prod.eta] using hmin
    have hh := redLength_heat_lower_test_in_chart F hF hi p (Phi n) U hsource hxU
      (hc n) (hVdomain hz).1 (G n z.1) (hinner z.1) a hxs phi hpd hm
    simp only [hright, Prod.eta] at hh
    exact sub_nonneg.mpr ((le_sub_iff_add_le').mpr hh)
  intro z hz phi hphi hmin
  have hh := DifferentialGeometry.Analysis.Viscosity.lower_test_ge_of_tendstoLocallyUniformlyOn
    (H := H g) (Hn := fun n => H (G n)) hV hcont hell hH hHconv htests hz phi hphi hmin
  exact (le_sub_iff_add_le').mp (sub_nonneg.mp hh)

end Pullback

end AncientKRF.Reduced
end
