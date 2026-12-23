import KRFSphere.Positive
import KRFSphere.Kernel
import KRFSphere.Plane

/-! # Hypotheses preserved when a flat complex line is removed -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Morse

namespace AncientKRF.Sphere
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

structure Curved (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (J : TangentJ 𝓘(ℝ,E) M) : Prop where
  kahler : IsKahler g J
  bk : ∀ x, BKAt g J x
  normalized : ∃ f : C^∞⟮𝓘(ℝ,E), M; ℝ⟯, normalizedGradientRicciSoliton g f
  bounded : ∃ D : ℝ, ∀ x, metricScalarAt g x ≤ D
  curved : ∃ x, 0 < metricScalarAt g x

theorem Curved.two (h : Curved g J) : 2 ≤ Module.finrank ℝ E := by
  by_contra! he
  obtain ⟨x,hx⟩ := h.curved
  exact hx.ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero g x
    (metricRm04At_eq_zero_of_finrank_le_one g (by omega) x))

theorem Curved.compact [ConnectedSpace M] (h : Curved g J)
    (hp : ∀ (x : M) (v : TangentSpace 𝓘(ℝ,E) x), v ≠ 0 → 0 < ricciTensor g x v v) :
    CompactSpace M := by
  let : NeZero (Module.finrank ℝ E) := ⟨by have := h.two; omega⟩
  obtain ⟨f,hf⟩ := h.normalized
  obtain ⟨D,hD⟩ := h.bounded
  obtain ⟨x,hx⟩ := h.curved
  obtain ⟨a,ha,hl⟩ := scalar_cutoff (D+1) (by linarith [hD x]) hf
    (fun x v => (h.kahler.contraction_bounds x (h.bk x) v).1) hp
  by_contra hnc
  let : NoncompactSpace M := not_compactSpace_iff.mp hnc
  have ht := normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hf
  obtain ⟨y,hy⟩ := (ht.eventually (eventually_gt_atTop (D/a))).exists
  have hs : D < a * f y := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hy
  exact (lt_min (lt_add_one D) hs).not_ge ((hl y).trans (hD y))

theorem Curved.alternative [SimplyConnectedSpace M] (h : Curved g J) :
    (CompactSpace M ∧ ∀ (x : M) (v : TangentSpace 𝓘(ℝ,E) x), v ≠ 0 → 0 < ricciTensor g x v v) ∨
    ∃ d : ℕ, Module.finrank ℝ E = d + 2 ∧ Nonempty (Product.PlaneSplit (fun _ => g) J d) := by
  by_cases hp : ∀ (x : M) (v : TangentSpace 𝓘(ℝ,E) x), v ≠ 0 → 0 < ricciTensor g x v v
  · exact Or.inl ⟨h.compact hp,hp⟩
  push Not at hp
  obtain ⟨x,v,hv,hn⟩ := hp
  have hr := ricci_nonneg h.kahler x (h.bk x) v
  rw [metricRicciAt_apply_eq_ricciTensor] at hr
  obtain ⟨f,hf⟩ := h.normalized
  have hp := parallel_ricci_kernel hf.2.1 h.kahler h.bk
  exact Or.inr (split_null h.kahler h.bk hf.1 hp hv (le_antisymm hn hr))

end AncientKRF.Sphere
end
