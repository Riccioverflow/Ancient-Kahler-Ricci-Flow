import KRFFactor.Balls
import KRFFactor.Kahler

/-! # Two limits with exactly the same sequence of backward scales -/
noncomputable section
open Bundle Manifold Set Filter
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
universe u v
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ} [NeZero n]
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

variable {m : ℕ} [NeZero m]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [T2Space (TangentBundle (𝓡 m) X)] [ConnectedSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}

/-- Restrict to a subsequence of the incoming scales, then a subsequence
of the extracted maps. The resulting index refers to the original scales. -/
def aligned (ht : ∀ i, 0 < T i) {α β : ℕ → ℕ} (ha : StrictMono α) (hb : StrictMono β)
    (c : MarkedLimit F o (T := T ∘ α) (fun i => ht (α i))) : MarkedLimit F o ht where
  P := c.P
  conn := c.conn
  complete := c.complete
  σ := α ∘ c.σ ∘ β
  mono := ha.comp (c.mono.comp hb)
  D := c.D ∘ β
  center i := c.center (β i)
  close K hK ε hε := hb.tendsto_atTop.eventually (c.close K hK ε hε)
  conv x v w := (c.conv x v w).comp hb.tendsto_atTop
  models := c.models.reindex hb.tendsto_atTop (Eventually.of_forall fun _ => rfl)
  riemann x := (c.riemann x).comp hb.tendsto_atTop
  tensor x v w z u := (c.tensor x v w z u).comp hb.tendsto_atTop

/-- The two finite-window Hamilton limits can be chosen successively.
The final ordinary subsequences also carry smooth complex structures. -/
theorem paired_windows
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    (nc : ∀ t ≤ 0, SliceNoncollapsed ((F.S.metric t).prod (G.S.metric t)) κ)
    (p : M) (q : X) (ht : ∀ i, 0 < T i) {a : ℝ} (ha : 0 < a) :
    ∃ (c : MarkedLimit F p ht) (α : ℕ → ℕ),
    ∃ (d : MarkedLimit G q (T := T ∘ c.σ ∘ α) (fun i => ht (c.σ (α i)))) (β : ℕ → ℕ),
      WindowWitness c ha ∧ WindowWitness d ha ∧ StrictMono α ∧ StrictMono β ∧
      Parallel.SmoothCharts (c.pulledJ J ∘ α ∘ d.σ ∘ β) (c.complex hk) ∧
      Parallel.SmoothCharts (d.pulledJ U ∘ β) (d.complex hk') := by
  obtain ⟨r,hr,v,hv,w,hw,h⟩ := uniform_balls hk hb hi hk' hb' hi' nc
  obtain ⟨c,hc⟩ := marked_limit hi p ht ha hr hv (fun i => (h _ (ht i) p q).1)
  obtain ⟨α,hα,hJ⟩ := c.smooth_complex hk
  obtain ⟨d,hd⟩ := marked_limit hi' q (T := T ∘ c.σ ∘ α) (fun i => ht (c.σ (α i)))
    ha hr hw (fun i => (h _ (ht (c.σ (α i))) p q).2)
  obtain ⟨β,hβ,hU⟩ := d.smooth_complex hk'
  exact ⟨c,α,d,β,hc,hd,hα,hβ,hJ.comp_subseq (d.mono.comp hβ),hU⟩

/-- Kähler data use one common index and the very maps used for the metric.
The reference metrics on the factors are at manuscript time −1. -/
theorem simultaneous_slices
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    (nc : ∀ t ≤ 0, SliceNoncollapsed ((F.S.metric t).prod (G.S.metric t)) κ)
    (p : M) (q : X) (ht : ∀ i, 0 < T i) :
    ∃ (c : MarkedLimit F p ht) (d : MarkedLimit G q ht)
      (A : TangentJ (𝓡 n) c.P.M) (B : TangentJ (𝓡 m) d.P.M),
      c.σ = d.σ ∧ IsKahler c.P.metric A ∧ IsKahler d.P.metric B ∧
      (∀ x, BKAt c.P.metric A x) ∧ (∀ x, BKAt d.P.metric B x) ∧
      Parallel.SmoothCharts (c.pulledJ J) A ∧ Parallel.SmoothCharts (d.pulledJ U) B := by
  obtain ⟨c,α,d,β,_,_,hα,hβ,hJ,hU⟩ := paired_windows hk hb hi hk' hb' hi' nc p q ht zero_lt_one
  let c' := aligned ht strictMono_id (hα.comp (d.mono.comp hβ)) c
  let d' := aligned ht (c.mono.comp hα) hβ d
  exact ⟨c',d',c.complex hk,d.complex hk',rfl,c.kahler hk,d.kahler hk',
    c.bk hk hb,d.bk hk' hb',hJ,hU⟩

end AncientKRF.Factor
end
