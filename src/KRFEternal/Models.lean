import KRFEternal.Control

/-!
# Global metrics representing the actual pullbacks locally

A fixed time slice admits a sequence of global smooth metrics on the
limit space. On a neighbourhood of any compact set these agree exactly
with the prescribed pullbacks for all sufficiently large indices.
-/
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

namespace AncientKRF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z] [T2Space Z]

def Models (g : SmoothRiemannianMetric I Z)
    (p : ℕ → (x : Z) → TangentSpace I x → TangentSpace I x → ℝ) : Prop :=
  ∃ G : ℕ → SmoothRiemannianMetric I Z,
    MetricCInfConvergenceOnCompacts G g g ∧ ∀ K : Set Z, IsCompact K →
      ∀ᶠ i in atTop, ∃ U : Set Z, IsOpen U ∧ K ⊆ U ∧
        ∀ x ∈ U, ∀ v w, (G i).inner x v w = p i x v w

theorem Models.reindex {g : SmoothRiemannianMetric I Z}
    {p q : ℕ → (x : Z) → TangentSpace I x → TangentSpace I x → ℝ}
    (h : Models g p) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    (he : ∀ᶠ i in atTop, p (f i) = q i) : Models g q := by
  obtain ⟨G,hG,hp⟩ := h
  refine ⟨G ∘ f, ?_, ?_⟩
  · intro K hK a ε hε
    obtain ⟨N,hN⟩ := hG K hK a ε hε
    exact eventually_atTop.1 ((hf.eventually (eventually_ge_atTop N)).mono
      (fun i hi => hN (f i) hi))
  · intro K hK
    filter_upwards [hf.eventually (hp K hK),he] with i hi heq
    rw [← heq]
    exact hi

end AncientKRF

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedFlowSeq.{u} (I := I)}
  {P : PointedRiemannianManifold.{u} (I := I)} {σ : ℕ → ℕ}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

def SliceModels (Φ : PointedCGHMaps X P σ) (φ : ℕ → ℕ)
    (g : ℝ → SmoothRiemannianMetric I P.M) : Prop :=
  ∀ t ∈ X.D.carrier, AncientKRF.Models (g t) (fun i x v w =>
    let f := Φ.map (φ i)
    ((X.term (σ (φ i))).S.metric t).inner (f x) (mfderiv I I f x v) (mfderiv I I f x w))

set_option maxHeartbeats 800000 in
theorem slice_models (Φ : PointedCGHMaps X P σ)
    {R : SmoothRiemannianMetric I P.M} {bf : BumpFamily Φ} {hsrc : SourceIsSigmaCompact Φ}
    {a b t₀ : ℝ} (h0 : t₀ ∈ Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b t₀ h0)
    (co : OpenMetricConvergenceData Φ R bf hsrc a b t₀) :
    SliceModels Φ co.φ co.gInf := by
  intro t ht
  have hto : t ∈ Ioo a b := by
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using ht
  obtain ⟨n,hn⟩ := Analysis.TimeInterval.RealTimeInterval.exists_window_nhds h0 hto
  have hw := mem_of_mem_nhds hn
  let G := fun k => gSeqExt Φ R bf hsrc (co.φ k) t
  refine ⟨G, ?_, ?_⟩
  · intro K hK p
    have cp : MetricCPConvergenceOn K p G (co.gInf t) R := by
      intro ε hε
      obtain ⟨N,hN⟩ := (OpenMetricConvergenceData.atWindow Φ co n).convergence K hK p ε hε
      exact ⟨N, fun k hk => hN k hk t hw⟩
    exact cp.change_reference hK _
  · intro K hK
    have he := DifferentialGeometry.RicciFlow.Compactness.Fields.eventually_gSeqExt_eq_pullback
      Φ R bf hsrc K hK
    filter_upwards [co.strictMono.tendsto_atTop.eventually he] with k hk
    obtain ⟨U,hU,hKU,_,heq⟩ := hk
    exact ⟨U,hU,hKU,heq t⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open
