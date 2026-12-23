import KRFAdvanced.Bridge
import KRFAdvanced.ScalarLimit
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.Volume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Hamilton

/-!
# Fixed-window compactness in Lemma 3.2

The interval is fixed before extraction. No injectivity-radius lower
bound, flow regularity certificate or convergence assumption is required.
The limit is a real Ricci flow. No complex structure is asserted on it here.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

universe u
namespace AncientKRF
variable {n : ℕ} [NeZero n]
local instance posRank : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

namespace Blowups

/-- Apply the volume-to-injectivity comparison uniformly to the time-zero slices. -/
theorem inj (B : Blowups F J κ A) (ha : 0 < A) :
    Nonempty (FlowScaleInjectivityBound (B.pointed ha)) := by
  have hk : 0 < κ := ((B.window 0).nc 0 (by simp [ha.le])).1
  let v := κ * (1/2 : ℝ)^n
  let C := 4 * (n : ℝ)^2 + 1
  have hv : 0 < v := by unfold v; positivity
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨ρ,hρ,h⟩ := Bounds.exists_uniform_injectivityRadius_of_base_ball_volume.{u}
    n (Nat.pos_of_ne_zero (NeZero.ne n)) (by norm_num : (0:ℝ) < 1/2) hv zero_lt_one hC
  refine ⟨⟨ρ,hρ,?_⟩⟩
  intro i
  let P := ((B.pointed ha).atZero).obj i
  have hz : |(0 : ℝ)| ≤ A := by simpa using ha.le
  have hz' : (0 : ℝ) ∈ (B.pointed ha).D.carrier := ⟨neg_neg_of_pos ha, ha⟩
  apply h P ((B.complete ha).complete_on i 0 hz')
  · have vol := (B.window i).volume (tolerance_le_one i) (on_window ha i hz') (B.center i)
    rw [finrank_euclideanSpace_fin] at vol
    exact vol
  · intro x _
    have bound := B.curvature i 0 hz x
    rw [finrank_euclideanSpace_fin] at bound
    exact bound.trans (le_add_of_nonneg_right zero_le_one)
  · change riemannianEDistOf ((B.term i).metric 0) (B.center i) (B.center i) < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr zero_lt_one

def scalar {D : RealTimeInterval} (L : PointedFlowData (I := 𝓡 n) D) (s : ℝ) (x : L.M) : ℝ :=
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) L.M := L.charted
  letI : IsManifold (𝓡 n) ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : T2Space L.M := L.t2
  L.S.scalar s x

omit [NeZero n] in
theorem limit_scalar (B : Blowups F J κ A) (ha : 0 < A)
    {L : PointedFlowData.{u} (I := 𝓡 n) (B.pointed ha).D}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (h : SmoothCGHConverges (B.pointed ha) L σ) :
    scalar L 0 L.basepoint = 1 ∧
    ∀ s ∈ (B.pointed ha).D.carrier, ∀ x : L.M, 0 ≤ scalar L s x ∧ scalar L s x ≤ 1 := by
  have bounds := B.scalar_of_convergence L.basepoint (scalar L) hσ
    (fun i => h.spatial.maps.map i) (fun i => h.spatial.maps.basepoint_map i) ha
    (fun s hs x => h.scalar_converges s (abs_lt.mp hs) x)
  exact ⟨bounds.1, fun s hs => bounds.2 s (abs_lt.mpr hs)⟩

theorem compactness [ConnectedSpace M] (B : Blowups F J κ A) (ha : 0 < A) :
    ∃ L : PointedFlowData.{u} (I := 𝓡 n) (B.pointed ha).D, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ Nonempty (SmoothCGHConverges (B.pointed ha) L σ) ∧
      (∀ s ∈ (B.pointed ha).D.carrier, MetricComplete (L.atTime s)) ∧
      scalar L 0 L.basepoint = 1 ∧
      ∀ s ∈ (B.pointed ha).D.carrier, ∀ x : L.M, 0 ≤ scalar L s x ∧ scalar L s x ≤ 1 := by
  obtain ⟨inj₀⟩ := B.inj ha
  obtain ⟨L,σ,hσ,⟨h⟩,hc⟩ := compactnessSolution
    (show (0 : ℝ) ∈ Set.Ioo (-A) A from ⟨neg_neg_of_pos ha, ha⟩)
    (B.pointed ha) rfl (B.complete ha) (B.bounded ha) inj₀ (fun _ => ‹ConnectedSpace M›)
  exact ⟨L,σ,hσ,⟨h⟩,hc,B.limit_scalar ha hσ h⟩

end Blowups

/-- The real compactness conclusion on any one prescribed interval.
The extraction and the limit may depend on A. -/
theorem AncientFlow.KappaSolution.fixed_window [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) (ha : 0 < A) :
    ∃ B : Blowups F J κ A, Tendsto B.time atTop atBot ∧
      ∃ L : PointedFlowData.{u} (I := 𝓡 n) (B.pointed ha).D, ∃ σ : ℕ → ℕ,
        StrictMono σ ∧ Nonempty (SmoothCGHConverges (B.pointed ha) L σ) ∧
        (∀ s ∈ Set.Ioo (-A) A, MetricComplete (L.atTime s)) ∧
        Blowups.scalar L 0 L.basepoint = 1 ∧
        ∀ s ∈ Set.Ioo (-A) A, ∀ x : L.M, 0 ≤ Blowups.scalar L s x ∧ Blowups.scalar L s x ≤ 1 := by
  obtain ⟨B⟩ := h.blowups fail ha
  exact ⟨B,B.escape h.bounded,B.compactness ha⟩

end AncientKRF
end
