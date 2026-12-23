import KRFShrinker.Models
import KRFShrinker.ChartHJ
import KRFShrinker.ChartTrace

/-! # Passing the trace and Hamilton–Jacobi tests to the H03 limit

Time for the limiting flow is −τ. The closed cylinder controls all
coefficients on the open test domain and keeps τ = 1 in the interior.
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
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel

local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀

variable (c : Seed B)

def chartLength (ℓ : ℝ → (space c).M → ℝ) (a : (space c).M) (z : ℝ × E₀) :=
  ℓ z.1 ((extChartAt (𝓡 n) a).symm z.2)

def chartGradientSq (a : (space c).M) (φ : ℝ × E₀ → ℝ) (z : ℝ × E₀) :=
  ∑ k : Fin N₀, ∑ j : Fin N₀,
    chartInvGramOnE ((limit c).metric (-z.1)) a k j z.2 *
      fderiv ℝ φ z (0, chartModelBasis E₀ j) * fderiv ℝ φ z (0, chartModelBasis E₀ k)

def chartLaplacian (a : (space c).M) (φ : ℝ × E₀ → ℝ) (z : ℝ × E₀) :=
  ∑ i : Fin N₀, ∑ j : Fin N₀,
    chartInvGramOnE ((limit c).metric (-z.1)) a i j z.2 *
      (fderiv ℝ (fderiv ℝ φ) z (0, chartModelBasis E₀ i) (0, chartModelBasis E₀ j) -
        ∑ k : Fin N₀, chartChristoffel ((limit c).metric (-z.1)) a i j k z.2 *
          fderiv ℝ φ z (0, chartModelBasis E₀ k))

def chartScalar (a : (space c).M) (z : ℝ × E₀) :=
  metricScalarAt ((limit c).metric (-z.1)) ((extChartAt (𝓡 n) a).symm z.2)

def chartHamiltonian (ℓ : ℝ → (space c).M → ℝ) (a : (space c).M)
    (φ : ℝ × E₀ → ℝ) (z : ℝ × E₀) :=
  fderiv ℝ φ z (1,0) + (1/2 : ℝ) * chartGradientSq c a φ z -
    (1/2 : ℝ) * chartScalar c a z + chartLength c ℓ a z / (2*z.1)

/-- Convert the H03 convergence to the time convention of the jet estimates. -/
theorem forward_window {σ : ℕ → ℕ}
    {G : ℕ → ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M}
    (hg : WindowMetrics c σ G) (K : Set (space c).M) (hK : IsCompact K)
    (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ t ∈ Icc (-2 : ℝ) (-(1/2)),
      metricDerivNormSupOn K r (G i (-t)) ((limit c).metric t) (space c).metric < ε := by
  apply eventually_atTop.1
  filter_upwards [hg.2 K hK r ε hε] with i hi
  intro t ht
  simpa only [neg_neg] using hi (-t) ⟨by linarith only [ht.2],by linarith only [ht.1]⟩

/-- Both test principles on the open time window. No smoothness or Lipschitz
hypothesis on the limiting potential is imposed. -/
theorem limit_tests [ConnectedSpace M] (p : M)
    {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ} (hl : WindowLimit c p σ ℓ)
    (a : (space c).M) {z : ℝ × E₀}
    (hz : z ∈ Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target) :
    (∀ φ : ℝ × E₀ → ℝ, ContDiffAt ℝ 1 φ z →
      (IsLocalMax (fun y => chartLength c ℓ a y - φ y) z → chartHamiltonian c ℓ a φ z ≤ 0) ∧
      (IsLocalMin (fun y => chartLength c ℓ a y - φ y) z → 0 ≤ chartHamiltonian c ℓ a φ z)) ∧
    (∀ φ : ℝ × E₀ → ℝ, ContDiffAt ℝ 2 φ z →
      IsLocalMin (fun y => chartLength c ℓ a y - φ y) z →
        fderiv ℝ φ z (1,0) + chartLaplacian c a φ z ≤
          ((N₀ : ℝ)/2 - chartLength c ℓ a z)/z.1) := by
  obtain ⟨G,hg⟩ := window_metrics c hl.1
  let e := extChartAt (𝓡 n) a
  obtain ⟨K,⟨hKn,hK⟩,hKt⟩ := (compact_basis_nhds z.2).mem_iff.mp
    ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz.2)
  let V := Ioo (1/2 : ℝ) 2 ×ˢ interior K
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_interior
  have hzV : z ∈ V := ⟨hz.1,mem_interior_iff_mem_nhds.mpr hKn⟩
  have hd : V ⊆ Ioi 0 ×ˢ e.target :=
    fun w hw => ⟨lt_trans (by norm_num : (0 : ℝ) < 1/2) hw.1.1,hKt (interior_subset hw.2)⟩
  have hcompact : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hKt)
  let C := fun i => B.T (index c (σ i))
  have hC : ∀ i, 0 < C i := fun _ => B.pos _
  let Φ := fun i => changeOfSpace c (σ i)
  let g := fun τ => (limit c).metric (-τ)
  have hlocal : ∀ᶠ i in atTop, ∃ U : TopologicalSpace.Opens (space c).M,
      e.symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set (space c).M) ⊆ (Φ i).source ∧
      ∀ τ : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 n) x,
        (G i τ).inner x v w = (C i)⁻¹ * (F.S.metric (-(C i * τ))).inner (Φ i x)
          (mfderiv (𝓡 n) (𝓡 n) (Φ i) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ i) x w) := by
    filter_upwards [hg.1 _ hcompact] with i hi
    obtain ⟨U,hKU,hs,hinner⟩ := hi
    refine ⟨U,?_,hs,hinner⟩
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact hKU ⟨w.2,interior_subset hw.2,rfl⟩
  have hf : TendstoLocallyUniformlyOn
      (fun i (w : ℝ × E₀) => redLength F.S 0 p (Φ i (e.symm w.2)) (C i * w.1))
      (chartLength c ℓ a) atTop V := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    intro u hu
    filter_upwards [hl.2.2 _ hcompact u hu] with i hi
    intro w hw
    exact hi (w.1,e.symm w.2) ⟨⟨hw.1.1.le,hw.1.2.le⟩,w.2,interior_subset hw.2,rfl⟩
  let P := fun w : ℝ × E₀ => (-w.1,w.2)
  have hP : Continuous P := continuous_fst.neg.prodMk continuous_snd
  have hPV : MapsTo P V (Ioo (-2) (-(1/2)) ×ˢ e.target) :=
    fun _ hw => ⟨⟨neg_lt_neg hw.1.2,neg_lt_neg hw.1.1⟩,(hd hw).2⟩
  have hPc : MapsTo P V (Iio 0 ×ˢ interior e.target) := by
    intro w hw
    refine ⟨neg_lt_zero.mpr (show 0 < w.1 from (hd hw).1),?_⟩
    rw [(isOpen_extChartAt_target (I := 𝓡 n) a).interior_eq]
    exact (hd hw).2
  have hs := (full c).solution
  have ha : (-3 : ℝ) < -2 := by norm_num
  have hb : (-2 : ℝ) < -(1/2) := by norm_num
  have hc : Icc (-3 : ℝ) (-(1/2)) ⊆ Iio 0 := fun _ h => h.2.trans_lt (by norm_num : -(1/2 : ℝ) < 0)
  have hr : Ioo (-3 : ℝ) (-(1/2)) ⊆ Iio 0 := Ioo_subset_Icc_self.trans hc
  let G' := fun i t => G i (-t)
  have hmet := forward_window c hg
  have hA (i j : Fin N₀) := (chartInvGram_locally_uniform_of_metric_convergence
    (limit c) hs ha hb hc hr G' (space c).metric hmet a i j).comp P hPV hP.continuousOn
  have hB (i j k : Fin N₀) := (chartChristoffel_locally_uniform_of_metric_convergence
    (limit c) hs ha hb hc hr G' (space c).metric hmet a i j k).comp P hPV hP.continuousOn
  have hR := (scalar_chart_convergence (limit c) hs ha hb hc hr G' (space c).metric hmet a).comp
    P hPV hP.continuousOn
  simp only [G',P,Function.comp_def,neg_neg] at hA hB hR
  have hca (i j : Fin N₀) := (MetricFamilySmoothOn.chartInvGramOnE_continuousOn
    hs.smoothMetric (J := Iio 0) Subset.rfl a i j).comp hP.continuousOn hPc
  have hcb (i j k : Fin N₀) := (MetricFamilySmoothOn.chartChristoffelOnE_continuousOn
    hs.smoothMetric (J := Iio 0) Subset.rfl (uniqueDiffOn_Iio 0) a i j k).comp hP.continuousOn hPc
  have hcr : ContinuousOn (chartScalar c a) V := by
    have hx : ContinuousOn (fun w : ℝ × E₀ => e.symm w.2) V :=
      (continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn (fun _ hw => (hd hw).2)
    have hmap : ContinuousOn (fun w : ℝ × E₀ => (-w.1,e.symm w.2)) V :=
      continuous_fst.neg.continuousOn.prodMk hx
    have hm : MapsTo (fun w : ℝ × E₀ => (-w.1,e.symm w.2)) V (Iio 0 ×ˢ univ) :=
      fun w hw => ⟨neg_lt_zero.mpr (show 0 < w.1 from (hd hw).1),mem_univ _⟩
    have hh := hs.scalarCont.comp hmap hm
    exact hh
  have hj := hj_chart_limit F B.sol B.sol.isTypeI p C hC Φ a hV hd G g hlocal
    hA hR hca hcr (chartLength c ℓ a) hf z hzV
  have ht := trace_chart_limit F B.sol B.sol.isTypeI p C hC Φ a hV hd G g hlocal
    hA hB hca hcb (chartLength c ℓ a) hf z hzV
  exact ⟨hj,ht⟩

end Backward
end AncientKRF
end
