import FullKRF.RealHeatTest

/-! # Viscosity limits in coordinates for the real flow
Adapted from H03-continue KRFShrinker.{ChartHJ,ChartTrace}.
-/

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowHeatTest.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

noncomputable section
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
open Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 3200000

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem hamilton_jacobi_test_in_chart
    (g : SmoothRiemannianMetric I M) (p : M) {t : ℝ} {x : M}
    (hx : x ∈ (chartAt H p).source)
    (hxint : extChartAt I p x ∈ interior (extChartAt I p).target)
    (phi : ℝ × E → ℝ) (hphi : DifferentiableAt ℝ phi (t, extChartAt I p x)) :
    deriv (fun s => phi (s, extChartAt I p x)) t +
      (1 / 2 : ℝ) * normGradSqFun g (fun y => phi (t, extChartAt I p y)) x =
    fderiv ℝ phi (t, extChartAt I p x) (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g p k i (extChartAt I p x) *
          fderiv ℝ phi (t, extChartAt I p x) (0, chartModelBasis E i) *
          fderiv ℝ phi (t, extChartAt I p x) (0, chartModelBasis E k) := by
  have ht := hphi.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (extChartAt I p x)))
  have hs := hphi.hasFDerivAt.comp (extChartAt I p x)
    ((hasFDerivAt_const t (extChartAt I p x)).prodMk (hasFDerivAt_id (extChartAt I p x)))
  have hg := normGradSqFun_comp_extChartAt g p (f := phi ∘ Prod.mk t) hx hxint
  have hdt : deriv (fun s => phi (s, extChartAt I p x)) t =
      fderiv ℝ phi (t, extChartAt I p x) (1, 0) := by
    simpa only [Function.comp_def, id_eq] using ht.deriv
  rw [hs.fderiv] at hg
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, Function.comp_def] at hg
  rw [hdt, hg]

end Coordinates

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N] [BoundarylessManifold I N]
  (F : AncientFlow I N) {κ b T : ℝ}
  [ConnectedSpace N] [NeZero (Module.finrank ℝ E)]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

omit [BoundarylessManifold I N] [NeZero (Module.finrank ℝ E)] in
private theorem redLength_upper_test_in_chart
    (hF : RealControl F)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (a : M) (hxa : x ∈ (chartAt H' a).source)
    (phi : ℝ × E' → ℝ) (hphi : DifferentiableAt ℝ phi (theta, extChartAt J a x))
    (htest : IsLocalMax (fun z : ℝ × E' =>
      redLength F.S 0 p (Φ ((extChartAt J a).symm z.2)) (c * z.1) - phi z)
      (theta, extChartAt J a x)) :
    fderiv ℝ phi (theta, extChartAt J a x) (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E'), ∑ i : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) g a k i (extChartAt J a x) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' i) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' k) -
      (1 / 2 : ℝ) * metricScalarAt g x +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) ≤ 0 := by
  have hxs : x ∈ (extChartAt J a).source := by
    simpa only [extChartAt_source] using hxa
  have hchart : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × E')
      (fun z : ℝ × M => (z.1, extChartAt J a z.2)) (theta, x) :=
    (mdifferentiableAt_prod_module_iff _).mpr ⟨mdifferentiableAt_fst,
      (mdifferentiableAt_extChartAt (I := J) hxa).comp (theta, x) (f := Prod.snd) mdifferentiableAt_snd⟩
  have hphiM : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi (z.1, extChartAt J a z.2)) (theta, x) :=
    hphi.mdifferentiableAt.comp (theta, x) hchart
  have htestM : IsLocalMax (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi (z.1, extChartAt J a z.2)) (theta, x) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (theta, x), z.2 ∈ (extChartAt J a).source :=
      continuous_snd.continuousAt.tendsto.eventually (by
        change (extChartAt J a).source ∈ 𝓝 x
        simpa only [extChartAt_source] using (chartAt H' a).open_source.mem_nhds hxa)
    filter_upwards [hchart.continuousAt.tendsto.eventually htest, hsrc] with z hz hzs
    simpa only [(extChartAt J a).left_inv hzs, (extChartAt J a).left_inv hxs] using hz
  have h := length_hj_upper_test_of_local_pullback_metric
    F hF p Φ U hU hx hc htheta g hg (fun t y => phi (t, extChartAt J a y)) hphiM htestM
  have hxint : extChartAt J a x ∈ interior (extChartAt J a).target := by
    rw [(isOpen_extChartAt_target (I := J) a).interior_eq]
    exact (extChartAt J a).map_source hxs
  rwa [hamilton_jacobi_test_in_chart g a hxa hxint phi hphi] at h

private theorem redLength_lower_test_in_chart
    (hF : RealControl F)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (a : M) (hxa : x ∈ (chartAt H' a).source)
    (phi : ℝ × E' → ℝ) (hphi : DifferentiableAt ℝ phi (theta, extChartAt J a x))
    (htest : IsLocalMin (fun z : ℝ × E' =>
      redLength F.S 0 p (Φ ((extChartAt J a).symm z.2)) (c * z.1) - phi z)
      (theta, extChartAt J a x)) :
    0 ≤ fderiv ℝ phi (theta, extChartAt J a x) (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E'), ∑ i : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) g a k i (extChartAt J a x) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' i) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' k) -
      (1 / 2 : ℝ) * metricScalarAt g x +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) := by
  have hxs : x ∈ (extChartAt J a).source := by
    simpa only [extChartAt_source] using hxa
  have hchart : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × E')
      (fun z : ℝ × M => (z.1, extChartAt J a z.2)) (theta, x) :=
    (mdifferentiableAt_prod_module_iff _).mpr ⟨mdifferentiableAt_fst,
      (mdifferentiableAt_extChartAt (I := J) hxa).comp (theta, x) (f := Prod.snd) mdifferentiableAt_snd⟩
  have hphiM : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi (z.1, extChartAt J a z.2)) (theta, x) :=
    hphi.mdifferentiableAt.comp (theta, x) hchart
  have htestM : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi (z.1, extChartAt J a z.2)) (theta, x) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (theta, x), z.2 ∈ (extChartAt J a).source :=
      continuous_snd.continuousAt.tendsto.eventually (by
        change (extChartAt J a).source ∈ 𝓝 x
        simpa only [extChartAt_source] using (chartAt H' a).open_source.mem_nhds hxa)
    filter_upwards [hchart.continuousAt.tendsto.eventually htest, hsrc] with z hz hzs
    simpa only [(extChartAt J a).left_inv hzs, (extChartAt J a).left_inv hxs] using hz
  have h := length_hj_lower_test_of_local_pullback_metric
    F hF p Φ U hU hx hc htheta g hg (fun t y => phi (t, extChartAt J a y)) hphiM htestM
  have hxint : extChartAt J a x ∈ interior (extChartAt J a).target := by
    rw [(isOpen_extChartAt_target (I := J) a).interior_eq]
    exact (extChartAt J a).map_source hxs
  rwa [hamilton_jacobi_test_in_chart g a hxa hxint phi hphi] at h

theorem hj_chart_limit
    (hF : RealControl F) (hi : F.IsTypeI) (p : N)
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
    (hA : ∀ k j : Fin (Module.finrank ℝ E'), TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => chartInvGramOnE (I := J) (G n z.1) a k j z.2)
      (fun z => chartInvGramOnE (I := J) (g z.1) a k j z.2) atTop V)
    (hR : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => metricScalarAt (G n z.1) ((extChartAt J a).symm z.2))
      (fun z => metricScalarAt (g z.1) ((extChartAt J a).symm z.2)) atTop V)
    (ha : ∀ k j : Fin (Module.finrank ℝ E'), ContinuousOn
      (fun z : ℝ × E' => chartInvGramOnE (I := J) (g z.1) a k j z.2) V)
    (hr : ContinuousOn (fun z : ℝ × E' => metricScalarAt (g z.1) ((extChartAt J a).symm z.2)) V)
    (ell : ℝ × E' → ℝ)
    (hell : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1))
      ell atTop V) :
    let H := fun (g : ℝ → SmoothRiemannianMetric J M) (z : ℝ × E') (r : ℝ)
        (P : (ℝ × E') →L[ℝ] ℝ) =>
      P (1, 0) + (1 / 2 : ℝ) * ∑ k : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) (g z.1) a k j z.2 * P (0, chartModelBasis E' j) * P (0, chartModelBasis E' k) -
      (1 / 2 : ℝ) * metricScalarAt (g z.1) ((extChartAt J a).symm z.2) + r / (2 * z.1)
    ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 1 phi z →
      (IsLocalMax (fun y => ell y - phi y) z → H g z (ell z) (fderiv ℝ phi z) ≤ 0) ∧
      (IsLocalMin (fun y => ell y - phi y) z → 0 ≤ H g z (ell z) (fderiv ℝ phi z)) := by
  let H := fun (g : ℝ → SmoothRiemannianMetric J M) (z : ℝ × E') (r : ℝ)
      (P : (ℝ × E') →L[ℝ] ℝ) =>
    P (1, 0) + (1 / 2 : ℝ) * ∑ k : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
      chartInvGramOnE (I := J) (g z.1) a k j z.2 * P (0, chartModelBasis E' j) * P (0, chartModelBasis E' k) -
    (1 / 2 : ℝ) * metricScalarAt (g z.1) ((extChartAt J a).symm z.2) + r / (2 * z.1)
  let f (n : ℕ) (z : ℝ × E') := redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1)
  have hH := DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.continuousOn_quadratic_hamiltonian
    (fun z hz => (hVdomain hz).1.ne') (chartModelBasis E') ha hr
  have hHconv :=
    DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.tendstoLocallyUniformlyOn_quadratic_hamiltonian
      (fun z hz => (hVdomain hz).1.ne') (chartModelBasis E') hA hR ha hr
  have hcont : ∀ᶠ n in atTop, ContinuousOn (f n) V := by
    apply hG.mono
    intro n hn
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
  have htests : ∀ᶠ n in atTop, ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 1 phi z →
      (IsLocalMax (fun y => f n y - phi y) z → H (G n) z (f n z) (fderiv ℝ phi z) ≤ 0) ∧
      (IsLocalMin (fun y => f n y - phi y) z → 0 ≤ H (G n) z (f n z) (fderiv ℝ phi z)) := by
    apply hG.mono
    intro n hn
    obtain ⟨U, himage, hsource, hinner⟩ := hn
    intro z hz phi hphi
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hxs : (extChartAt J a).symm z.2 ∈ (chartAt H' a).source := by
      simpa only [extChartAt_source] using (extChartAt J a).map_target (hVdomain hz).2
    have hright : extChartAt J a ((extChartAt J a).symm z.2) = z.2 :=
      (extChartAt J a).right_inv (hVdomain hz).2
    have hpd : DifferentiableAt ℝ phi z := hphi.differentiableAt (by norm_num)
    have hupper := redLength_upper_test_in_chart F hF p (Phi n) U hsource hxU
      (hc n) (hVdomain hz).1 (G n z.1) (hinner z.1) a hxs phi
    have hlower := redLength_lower_test_in_chart F hF p (Phi n) U hsource hxU
      (hc n) (hVdomain hz).1 (G n z.1) (hinner z.1) a hxs phi
    simp only [hright, Prod.eta] at hupper hlower
    exact ⟨hupper hpd, hlower hpd⟩
  dsimp only
  intro z hz phi hphi
  constructor
  · intro hmax
    exact DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.upper_test_le_of_tendstoLocallyUniformlyOn
      (H := H g) (Hn := fun n => H (G n)) hV hcont hell hH hHconv
      (htests.mono fun n hn z hz phi hp => (hn z hz phi hp).1) hz phi hphi hmax
  · intro hmin
    exact DifferentialGeometry.Analysis.Viscosity.HamiltonJacobi.lower_test_ge_of_tendstoLocallyUniformlyOn
      (H := H g) (Hn := fun n => H (G n)) hV hcont hell hH hHconv
      (htests.mono fun n hn z hz phi hp => (hn z hz phi hp).2) hz phi hphi hmin

end Pullback

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem scalar_chart_convergence
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (g n t) (S.metric t) R < epsilon)
    (p : M) :
    TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E) => metricScalarAt (g n z.1) ((extChartAt I p).symm z.2))
      (fun z => metricScalarAt (S.metric z.1) ((extChartAt I p).symm z.2)) atTop
      (Ioo c b ×ˢ (extChartAt I p).target) := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) p))).mpr
  intro Q hQt hQ
  have hK : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hKt : Prod.snd '' Q ⊆ (extChartAt I p).target := by
    rintro y ⟨z, hz, rfl⟩
    exact (hQt hz).2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  obtain ⟨N, hN⟩ := uniform_metricScalar_jets_of_metric_convergence_on_closed_interval
    S hS hac hcb hslab hreg g R isCompact_Icc Subset.rfl hconv p hK hKt 0
      (epsilon / 2) (half_pos hepsilon)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  have hh := hN n hn z.1 ⟨(hQt hz).1.1.le, (hQt hz).1.2.le⟩ z.2 ⟨z, hz, rfl⟩
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at hh
  rw [dist_comm, dist_eq_norm]
  exact hh.trans_lt (half_lt_self hepsilon)

end Metric

end AncientKRF.RealReduced
end

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowHeatTest.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

noncomputable section
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
open Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 3200000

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
  (F : AncientFlow I N) {κ b T : ℝ}
  [ConnectedSpace N] [NeZero (Module.finrank ℝ E)]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

private theorem redLength_heat_lower_test_in_chart
    (hF : RealControl F) (hi : F.IsTypeI)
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
    (hF : RealControl F) (hi : F.IsTypeI) (p : N)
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

end AncientKRF.RealReduced
end
