import KRFPropagation.MassLimit

/-! # The reduced potential of a terminal blow-down on its marked slice -/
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


variable [ConnectedSpace M]


open Set

/-- The auxiliary subsequence still uses the original marked manifold,
its metric and its comparison maps. -/
theorem mass_after_extraction (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    (hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (f : (space c).M → ℝ)
    (hf : ∀ x, Tendsto (fun i => pulled c p (ψ i) x) atTop (𝓝 (f x))) :
    normalizedShrinkerMass (space c).metric f = asymptoticReducedVolume F.S 0 p := by
  let C := B.reindex (c.compactness.strictMono.comp hψ)
  let D : CanonicalMetricCompactness (C.pointed zero_lt_one).atZero :=
    Initial.reindex c.toCanonicalMetricCompactness hψ
  have he (i : ℕ) : C.p i = p := hp (c.compactness.subseq (ψ i))
  exact exact_mass C p he B.sol.typeI_bound hdim D f hf

/-- The same quadratic bounds pass to the limit at every point.
The leading coefficient in each direction is 1/4. -/
theorem growth_after_extraction (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    (hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    {K : ℝ} (hk : 0 < K) (k : Propagation.Cap F K)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (f : (space c).M → ℝ)
    (hf : ∀ x, Tendsto (fun i => pulled c p (ψ i) x) atTop (𝓝 (f x)))
    (x : (space c).M) :
    (max 0 (radial c x - distortion (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K))^2/4 ≤
        f x ∧ f x ≤ K^2 + (radial c x)^2/4 := by
  let D := distortion (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K
  have hu : Continuous (fun r : ℝ => K^2+r^2/4) := by fun_prop
  have hl : Continuous (fun r : ℝ => (max 0 (r-D))^2/4) := by fun_prop
  have hd := (radial_limit c p hp x).comp hψ.tendsto_atTop
  constructor
  · apply le_of_tendsto_of_tendsto ((hl.tendsto _).comp hd) (hf x)
    exact Eventually.of_forall fun i => normalized_lower B.sol k hk hdim le_rfl
      (B.pos (c.compactness.subseq (ψ i))) p (c.compactness.maps.map (ψ i) x)
  · apply le_of_tendsto_of_tendsto (hf x) ((hu.tendsto _).comp hd)
    exact Eventually.of_forall fun i => normalized_upper B.sol k le_rfl
      (B.pos (c.compactness.subseq (ψ i))) p (c.compactness.maps.map (ψ i) x)

/-- The existence result is for a continuous potential on the time −1
slice. It does not assert the differential shrinking equation. -/
theorem potential (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    {a : ℝ} (ha : a ≤ 0) {z : M} (hz : metricRm04At (F.S.metric a) z ≠ 0) :
    ∃ (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)), StrictMono ψ ∧
      (∀ A : Set (space c).M, IsCompact A →
        TendstoUniformlyOn (fun i => pulled c p (diag c (ψ i))) f atTop A) ∧
      normalizedShrinkerMass (space c).metric f = asymptoticReducedVolume F.S 0 p ∧
      0 < normalizedShrinkerMass (space c).metric f ∧
      normalizedShrinkerMass (space c).metric f ≤ 1 ∧
      ∃ η > (0:ℝ), ∃ K > (0:ℝ), ∃ D > (0:ℝ), ∀ x,
        max η ((max 0 (radial c x-D))^2/4) ≤ f x ∧ f x ≤ K^2 + (radial c x)^2/4 := by
  obtain ⟨ψ,f,hψ,hf⟩ := extract_potential c p hp (diag_mono c)
  have hm := (diag_mono c).comp hψ
  have hlim (x : (space c).M) : Tendsto (fun i => pulled c p (diag c (ψ i)) x) atTop (𝓝 (f x)) :=
    (hf {x} isCompact_singleton).tendsto_at (mem_singleton x)
  have hdim := nonsmall hz
  have hmass := mass_after_extraction c p hp hdim hm f hlim
  obtain ⟨K,hK,k⟩ := Propagation.cap_of_decay B.sol.typeI_bound
  have hlo := asymptotic_lower B.sol k hK le_rfl p
  have h1 := asymptoticReducedVolume_le_redVolume F.S 0 p one_pos
  have h2 := volume_le_one B.sol le_rfl p one_pos
  refine ⟨ψ,f,hψ,hf,hmass,?_,?_,?_⟩
  · rw [hmass]
    exact (constant_pos _ (B.sol.nc 0 le_rfl).1 hK).trans_le hlo
  · rw [hmass]
    exact h1.trans h2
  obtain ⟨η,hη,_,_,hgap⟩ := terminal_gap_fixed B.sol ha hz
  refine ⟨η,hη,K,hK,_,distortion_pos (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) hK,?_⟩
  intro x
  obtain ⟨hu,hw⟩ := growth_after_extraction c p hp hdim hK k hm f hlim x
  refine ⟨max_le ?_ hu,hw⟩
  apply ge_of_tendsto (hlim x)
  have ht := B.large.comp (c.compactness.strictMono.comp hm).tendsto_atTop
  filter_upwards [ht.eventually (hgap 0 le_rfl p)] with i hi
  exact (le_max_left _ _).trans (hi.2 (c.compactness.maps.map (diag c (ψ i)) x))

end Backward
end AncientKRF
