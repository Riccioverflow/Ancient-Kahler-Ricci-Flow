import FullKRF.RealFlux
import DifferentialGeometry.Analysis.Parabolic.WeakEquationManifold
import DifferentialGeometry.Analysis.Parabolic.WeakEquationExhaustion

/-! # The normalized gradient shrinking equation on the limit
Adapted from H03-continue KRFShrinker.{Tensor,Equality,Soliton}.
-/

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # Global tensor tests from the local weak inequality -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set
open scoped NNReal
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Chart

local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀
local notation "W₀" => Icc (1/2 : ℝ) 2
variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
private local instance : MeasurableSpace (space c).M := borel (space c).M
private local instance : BorelSpace (space c).M := ⟨rfl⟩

private local instance : MeasurableSpace E₀ := borel E₀
private local instance : BorelSpace E₀ := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

omit [ConnectedSpace M] in
theorem gram_time_cont (α : (space c).M) (i j : Fin N₀) :
    ContinuousOn (fun z : ℝ × (space c).M =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
        ((limit c).metric (0-z.1)) α z.2 i j)
      (Ioo (1/2 : ℝ) 2 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet) := by
  have hmap : ContinuousOn (fun z : ℝ × (space c).M => (0 - z.1, z.2))
      (Ioo (1/2 : ℝ) 2 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet) :=
    ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
  have hmaps : MapsTo (fun z : ℝ × (space c).M => (0 - z.1, z.2))
      (Ioo (1/2 : ℝ) 2 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet)
      (Iio 0 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet) :=
    fun z hz => ⟨show 0 - z.1 < 0 from sub_neg.mpr (lt_trans (by norm_num : (0:ℝ) < 1/2) hz.1.1), hz.2⟩
  have hc : ContinuousOn
      ((fun z : ℝ × (space c).M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix ((limit c).metric z.1) α z.2 i j) ∘
        (fun z : ℝ × (space c).M => (0 - z.1, z.2)))
      (Ioo (1/2 : ℝ) 2 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet) :=
    ((full c).solution.smoothMetric.chartGramMatrix_continuousOn_carrier α i j).comp hmap hmaps
  exact hc

theorem tensor_le (hl : WindowLimit c p σ ℓ) (hcont : ∀ t, Continuous (ℓ t))
    (χ : C((space c).M, ℝ)) (hχc : HasCompactSupport (χ : (space c).M → ℝ)) (hχ0 : ∀ x, 0 ≤ χ x)
    {C : ℝ≥0} (hχ : ∀ x y, edist (χ x) (χ y) ≤ C * riemannianEDistOf (reference c) x y)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo (1/2 : ℝ) 2) (hψ0 : ∀ t, 0 ≤ ψ t) :
    let u := fun t => perelmanDensity (N₀) t (ℓ t)
    let g := fun t => (limit c).metric (0 - t)
    Integrable (fun t => ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) volume ∧
    Integrable (fun t => deriv ψ t * ∫ x, u t x * χ x
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) volume ∧
    (∫ t, ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) ≤
      ∫ t, deriv ψ t * ∫ x, u t x * χ x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let : LocallyCompactSpace (space c).M := ChartedSpace.locallyCompactSpace E₀ _
  let u : ℝ → C((space c).M, ℝ) := fun t =>
    ⟨perelmanDensity N₀ t (ℓ t), continuous_const.mul (Real.continuous_exp.comp (hcont t).neg)⟩
  apply Analysis.Parabolic.integral_tensor_test_le_of_chart_weak_le isOpen_Ioo
    (fun t => (limit c).metric (0 - t)) u
    (density_lip c p hl) (gram_time_cont c)
    (fun α φ hφ hφc hφs hφ0 => limit_weak_le c p hl α hφ hφc hφs hφ0)
    (reference c) χ hχc hχ0 hχ hψ hψc hψs hψ0

end RealBackward
end AncientKRF
end

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # Equality for signed chart tests by exhaustion and localization -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set
open scoped NNReal
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Chart

local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀
local notation "W₀" => Icc (1/2 : ℝ) 2
variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
private local instance : MeasurableSpace (space c).M := borel (space c).M
private local instance : BorelSpace (space c).M := ⟨rfl⟩

private local instance : MeasurableSpace E₀ := borel E₀
private local instance : BorelSpace E₀ := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

theorem tensor_eq (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (hcont : ∀ t, Continuous (ℓ t))
    (α : (space c).M) (χ : C((space c).M, ℝ)) (hχc : HasCompactSupport (χ : (space c).M → ℝ)) (hχ0 : ∀ x, 0 ≤ χ x)
    (hχsm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (χ : (space c).M → ℝ))
    (hχs : tsupport (χ : (space c).M → ℝ) ⊆ (chartAt E₀ α).source)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo (1/2 : ℝ) 2) (hψ0 : ∀ t, 0 ≤ ψ t) :
    let u := fun t => perelmanDensity (N₀) t (ℓ t)
    let g := fun t => (limit c).metric (0 - t)
    Integrable (fun t => ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) volume ∧
    Integrable (fun t => deriv ψ t * ∫ x, u t x * χ x
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) volume ∧
    (∫ t, ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) =
      ∫ t, deriv ψ t * ∫ x, u t x * χ x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let : LocallyCompactSpace (space c).M := ChartedSpace.locallyCompactSpace E₀ _
  let u : ℝ → C((space c).M, ℝ) := fun t =>
    ⟨perelmanDensity N₀ t (ℓ t), continuous_const.mul (Real.continuous_exp.comp (hcont t).neg)⟩
  let g : ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M := fun t => (limit c).metric (0 - t)
  have hR : RiemannianMetricComplete (reference c) :=
    reference_complete c
  obtain ⟨Cχ, hCχ⟩ := DifferentialGeometry.Geometry.Operator.Gradient.exists_lipschitz_constant_of_smooth_compact_support
    (reference c) hR hχsm hχc
  have hwχ := tensor_le c p hl hcont χ hχc hχ0 hCχ hψ hψc hψs hψ0
  refine ⟨hwχ.1, hwχ.2.1, ?_⟩
  let a : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha0 (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  let ζ : ℕ → C((space c).M, ℝ) := fun n =>
    ⟨fun x => Analysis.Calculus.Cutoff.Profile.evalue
      ((a n : ℝ≥0∞) * riemannianEDistOf (reference c) (space c).basepoint x),
      Analysis.Calculus.Cutoff.Profile.continuous_evalue.comp
        ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
          (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (reference c) (space c).basepoint))⟩
  have hu : LocallyLipschitzOn (Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) α).target)
      (fun z : ℝ × E₀ => u z.1 ((extChartAt (𝓡 n) α).symm z.2)) :=
    density_lip c p hl α
  have hχi (t : ℝ) (ht : t ∈ Ioo (1/2 : ℝ) 2) :
      Integrable (fun x => (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x))
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) := by
    have hus : LocallyLipschitzOn (extChartAt (𝓡 n) α).target (scalarOnE (I := 𝓡 n) α (u t)) := by
      apply locallyLipschitzOn_iff_restrict.mpr
      have hmap : LipschitzWith 1 (fun x : (extChartAt (𝓡 n) α).target =>
          (⟨(t, x.1), ht, x.2⟩ : Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) α).target)) := by
        simpa only [one_mul, Function.comp_apply] using
          ((LipschitzWith.prodMk_left t).comp (LipschitzWith.subtype_val (extChartAt (𝓡 n) α).target)).subtype_mk
            (fun x => ⟨ht, x.2⟩)
      have hh : LocallyLipschitz
          (((Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) α).target).domRestrict
            (fun z : ℝ × E₀ => u z.1 ((extChartAt (𝓡 n) α).symm z.2))) ∘
            (fun x : (extChartAt (𝓡 n) α).target =>
              (⟨(t, x.1), ht, x.2⟩ : Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) α).target))) :=
        hu.restrict.comp hmap.locallyLipschitz
      exact hh
    have hχchart : ContDiffOn ℝ 1 (scalarOnE (I := 𝓡 n) α χ) (extChartAt (𝓡 n) α).target :=
      (scalarOnE_contDiffOn α hχsm).of_le (by simp)
    exact Analysis.integrable_inner_gradFun_of_locallyLipschitzOn_chart (g t) α (u t) χ hus
      (hχchart.locallyLipschitzOn_of_isOpen (isOpen_extChartAt_target (I := 𝓡 n) α)) hχc hχs
  apply Analysis.Parabolic.integral_tensor_test_eq_of_exhaustion (reference c) g u hψs
    (fun η hηc hη0 hηL => by
      obtain ⟨Cη, hCη⟩ := hηL
      exact tensor_le c p hl hcont η hηc hη0 hCη hψ hψc hψs hψ0)
    χ hχc hχ0 ⟨Cχ, hCχ⟩ hχi ζ
    (fun n => DifferentialGeometry.Geometry.Comparison.hasCompactSupport_distance_cutoff
      (reference c) hR (space c).basepoint (ha0 n))
    (fun n x => (Analysis.Calculus.Cutoff.Profile.evalue_mem_Icc _).1)
    (fun n => ⟨⟨Analysis.Calculus.Cutoff.Profile.derivBound, Analysis.Calculus.Cutoff.Profile.derivBound_nonneg⟩ * a n,
      DifferentialGeometry.Geometry.Comparison.edist_distance_cutoff_le (reference c) (space c).basepoint (a n)⟩)
    (fun n t ht => ?_)
    (DifferentialGeometry.Geometry.Comparison.eventually_distance_cutoff_eq_one_on_isCompact
      (reference c) (space c).basepoint hχc a ha)
    (cutoff_defect c p hl hmass hψ hψs a ha)
  exact flux_slice c p hl hmass (a n) ⟨t,ht.1.le,ht.2.le⟩

/-- It suffices that the extension outside the window be continuous in space
on each fixed slice. This is achieved by a constant extension at the ends. -/
theorem weak_eq_of_extension (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (hcont : ∀ t, Continuous (ℓ t)) : WeakHeat c ℓ := by
  intro α φ hφ hφc hφs
  let : ConnectedSpace (space c).M := c.targetConn
  let : LocallyCompactSpace (space c).M := ChartedSpace.locallyCompactSpace E₀ _
  let u : ℝ → C((space c).M, ℝ) := fun t =>
    ⟨perelmanDensity N₀ t (ℓ t), continuous_const.mul (Real.continuous_exp.comp (hcont t).neg)⟩
  symm
  apply Analysis.Parabolic.integral_chart_test_eq_of_tensor_test isOpen_Ioo
    (fun t => (limit c).metric (0-t)) α u
    (density_lip c p hl α) (gram_time_cont c α)
    (fun ψ hψ hψc hψs hψ0 => limit_weak_le c p hl α
      ((hψ.of_le (by simp) : ContDiff ℝ 1 ψ).locallyLipschitz.locallyLipschitzOn)
      hψc hψs hψ0)
    (fun χ hχsm hχc hχs hχ0 ψ hψ hψc hψs hψ0 =>
      (tensor_eq c p hl hmass hcont α χ hχc hχ0 hχsm hχs
        (hψ.of_le (by simp)) hψc hψs hψ0).2.2)
    hφ hφc hφs

end RealBackward
end AncientKRF
end

/-! # From mass conservation to a normalized gradient shrinking soliton

The limit is specified only on the closed window. Freezing its values at the
two ends is enough to supply globally defined spatial slices to the test
function argument. All conclusions concern the original values.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}

/-- The original potential is unchanged throughout the time window. -/
theorem heat_extension (hl : WindowLimit c p σ ℓ) (hm : WindowMass c p ℓ) :
    ∃ f : ℝ → (space c).M → ℝ, EqOn f ℓ (Icc (1/2 : ℝ) 2) ∧
      WindowLimit c p σ f ∧ WindowMass c p f ∧ WeakHeat c f ∧ Heat c f ∧ HJ c f := by
  have hab : (1/2 : ℝ) ≤ 2 := by norm_num
  let f := fun t => ℓ (projIcc (1/2) 2 hab t)
  have he : EqOn f ℓ (Icc (1/2 : ℝ) 2) := by
    intro t ht
    unfold f
    rw [projIcc_of_mem hab ht]
  have hcont : ∀ t, Continuous (f t) := by
    intro t
    have h := (density_potential_cont c p hl).comp
      ((continuous_const (y := projIcc (1/2) 2 hab t)).prodMk
        (continuous_id : Continuous (id : (space c).M → (space c).M)))
    exact h
  have hw : WindowLimit c p σ f := by
    refine ⟨hl.1,hl.2.1.congr ?_,fun A hA => (hl.2.2 A hA).congr_right ?_⟩
    · intro z hz
      exact congrFun (he hz.1) z.2
    · intro z hz
      exact congrFun (he hz.1).symm z.2
  have hmf : WindowMass c p f := by
    intro t ht ht'
    rw [he ht]
    exact hm t ht ht'
  have hweak := weak_eq_of_extension c p hw hmf hcont
  have hheat := heat_of_weak c (density_lip c p hw) hweak
  exact ⟨f,he,hw,hmf,hweak,hheat,hj_of_heat c p hw hheat⟩

theorem shrinker_on_window (hl : WindowLimit c p σ ℓ) (hm : WindowMass c p ℓ)
    {t : ℝ} (ht : t ∈ Ioo (1/2 : ℝ) 2) :
    ∃ h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (ℓ t),
      gradientRicciSoliton ((limit c).metric (-t)) ⟨ℓ t,h⟩ (1/t) ∧
      hamiltonNormalized ((limit c).metric (-t)) ⟨ℓ t,h⟩ (1/t) := by
  obtain ⟨f,he,_,_,_,hu,hj⟩ := heat_extension c p hl hm
  rw [← he (Ioo_subset_Icc_self ht)]
  exact shrinker_of_heat_hj c f hu hj ht

theorem shrinker_at_one (hl : WindowLimit c p σ ℓ) (hm : WindowMass c p ℓ)
    {f : (space c).M → ℝ} (he : ℓ 1 = f) :
    ∃ h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f,
      gradientRicciSoliton (space c).metric ⟨f,h⟩ 1 ∧
      hamiltonNormalized (space c).metric ⟨f,h⟩ 1 := by
  obtain ⟨g,hg,hw,_,_,hu,_⟩ := heat_extension c p hl hm
  exact shrinker_at_one_of_heat c p hw ((hg (by norm_num : (1:ℝ) ∈ Icc (1/2 : ℝ) 2)).trans he) hu

end RealBackward
end AncientKRF
end
