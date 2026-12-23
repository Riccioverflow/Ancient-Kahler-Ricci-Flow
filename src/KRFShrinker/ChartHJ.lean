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
  (F : AncientFlow I N) {J₀ : TangentJ I N} {κ b T : ℝ}
  [ConnectedSpace N] [NeZero (Module.finrank ℝ E)]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

omit [BoundarylessManifold I N] [NeZero (Module.finrank ℝ E)] in
private theorem redLength_upper_test_in_chart
    (hF : F.KappaSolution J₀ κ)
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
    (hF : F.KappaSolution J₀ κ)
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

end AncientKRF.Reduced
end
