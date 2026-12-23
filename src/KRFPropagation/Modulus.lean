import KRFPropagation.Ascoli
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! # A common modulus on sublevels of the normalized potential -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s δ : ℝ}


theorem small_factor (K B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), δ ≤ 1/2 ∧
      (factor K δ-1)*B+(1+8*K^2)*δ/2 < ε := by
  let f := fun δ : ℝ => (factor K δ-1)*B+(1+8*K^2)*δ/2
  have hc : Continuous f := by unfold f factor; fun_prop
  have hz : f 0 < ε := by simpa [f,factor] using hε
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), f d < ε :=
    ((hc.tendsto 0).eventually (Iio_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ d in 𝓝[>] (0:ℝ), d < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h1,h2⟩ := (hp.and (hl.and he)).exists
  exact ⟨δ,hδ,h1.le,h2⟩

theorem modulus (h : F.KappaSolution J κ) (k : Propagation.Cap F K) (B : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ b ≤ (0:ℝ), ∀ (T : ℝ) (ht : 0 < T) (p x y : M),
      redLength F.S b p x T ≤ B → redLength F.S b p y T ≤ B →
      (riemannianEDistOf (slice F b ht) x y).toReal ≤ η →
        dist (redLength F.S b p x T) (redLength F.S b p y T) < ε := by
  obtain ⟨δ,hd,hle,hs⟩ := small_factor K B hε
  refine ⟨δ^2,by positivity,?_⟩
  intro b hb T ht p x y hx hy hxy
  have hab (u v : M) (hu : redLength F.S b p u T ≤ B)
      (h1 : (riemannianEDistOf (slice F b ht) u v).toReal ≤ δ^2) :
      redLength F.S b p v T - redLength F.S b p u T < ε := by
    have hm := length_move h k hb ht hd hle p u v h1
    have hpos := sub_nonneg.mpr (factor_ge (K := K) hd.le)
    linarith only [hm,mul_le_mul_of_nonneg_left hu hpos,hs]
  have hyx := hab x y hx hxy
  rw [riemannianEDistOf_comm] at hxy
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hyx],hab y x hy hxy⟩

end AncientKRF.Reduced
