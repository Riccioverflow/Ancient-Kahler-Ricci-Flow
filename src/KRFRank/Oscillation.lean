import KRFRank.ScalarBlowdown

/-! # A scalar curvature criterion at infinity -/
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
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false

variable [CompactSpace M] {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}
  {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {f : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}

/-- Only the scalar oscillation in units of backward time needs to tend to zero. -/
def SmallOscillation (F : AncientFlow (𝓡 n) M) (s ε : ℝ) : Prop :=
  ∀ x y, s * F.S.scalar (-s) x - s * F.S.scalar (-s) y ≤ ε

theorem Blowdown.scalar_of_oscillation (hc : Blowdown F J κ p ht P B f V)
    (ho : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, SmallOscillation F (T i) ε) :
    ∀ x y, metricScalarAt P.metric x = metricScalarAt P.metric y := by
  obtain ⟨σ,hσ,hg⟩ := hc.scalar_approximation
  have hlo (x y : P.M) : metricScalarAt P.metric x ≤ metricScalarAt P.metric y := by
    by_contra! hlt
    let δ := (metricScalarAt P.metric x - metricScalarAt P.metric y)/3
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by norm_num)
    obtain ⟨i,⟨e,he⟩,hi⟩ := ((hg δ hδ).and (hσ.tendsto_atTop.eventually (ho δ hδ))).exists
    have hx := (abs_lt.mp (he x)).1
    have hy := (abs_lt.mp (he y)).2
    have hz := hi (e x) (e y)
    unfold δ at hx hy hz
    linarith only [hx,hy,hz]
  exact fun x y => (hlo x y).antisymm (hlo y x)

theorem Blowdown.classification_iff_scalar_four (hc : Blowdown F J κ p ht P B f V)
    (h : F.KappaSolution J κ) (hd : n = 4) (hu : Tendsto T atTop atTop) :
    Classification F J ↔ ∀ x y, metricScalarAt P.metric x = metricScalarAt P.metric y := by
  constructor
  · intro hf
    apply hc.scalar_of_oscillation
    intro ε hε
    refine Eventually.of_forall fun i x y => ?_
    rw [hf.scalar_constant (neg_nonpos.mpr (ht i).le) x y,sub_self]
    exact hε.le
  exact fun hr => hc.classification_of_constant_potential_four h hd hu
    (hc.constant_of_scalar hr)

theorem Blowdown.classification_iff_potential_four (hc : Blowdown F J κ p ht P B f V)
    (h : F.KappaSolution J κ) (hd : n = 4) (hu : Tendsto T atTop atTop) :
    Classification F J ↔ ∀ x y, f x = f y :=
  ⟨fun hf => hc.constant_of_scalar ((hc.classification_iff_scalar_four h hd hu).mp hf),
    hc.classification_of_constant_potential_four h hd hu⟩

end Backward

open Backward

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.classification_iff_oscillation_four
    (h : F.KappaSolution J κ) (hd : n = 4) :
    Classification F J ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, SmallOscillation F s ε := by
  constructor
  · intro hf ε hε
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs x y
    rw [hf.scalar_constant (neg_nonpos.mpr hs) x y,sub_self]
    exact hε.le
  intro ho
  have pick (i : ℕ) : ∃ s ≥ (i:ℝ)+1, SmallOscillation F s (tolerance i) :=
    frequently_atTop.mp (ho _ (tolerance_pos i)) _
  choose s hs he using pick
  have ht (i) : 0 < s i := lt_of_lt_of_le (by positivity) (hs i)
  have hu : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hs i)) tendsto_natCast_atTop_atTop
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  rcases flat_or_blowdown h p ht hu with hf | ⟨P,B,f,V,hc⟩
  · exact Or.inl hf
  apply (hc.classification_iff_scalar_four h hd hu).mpr
  apply hc.scalar_of_oscillation
  intro ε hε
  filter_upwards [tolerance_zero.eventually (gt_mem_nhds hε)] with i hi x y
  exact (he i x y).trans (le_of_lt hi)

end AncientKRF
end
