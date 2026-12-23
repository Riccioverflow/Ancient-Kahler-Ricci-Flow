import KRFRank.NullRay

/-! # A pointwise compactness criterion in complex dimension two -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}



variable {g : SmoothRiemannianMetric (𝓡 n) M} {x : M}

def OrthogonalNull (g : SmoothRiemannianMetric (𝓡 n) M)
    (J : TangentJ (𝓡 n) M) (x : M) : Prop :=
  ∃ u v : TangentSpace (𝓡 n) x, u ≠ 0 ∧ v ≠ 0 ∧
    g.inner x u v = 0 ∧ g.inner x u (J x v) = 0 ∧ bisec (paperRm g x) (J x) u v = 0

omit [ConnectedSpace M] [SigmaCompactSpace M] in
theorem orthogonal_null_of_rank_drop (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : 2 < n) (hr : ricciRank g x < n) : OrthogonalNull g J x := by
  have hneg : ¬ ∀ v : TangentSpace (𝓡 n) x, v ≠ 0 → 0 < ricciTensor g x v v := by
    intro h
    have e := (hk.rank_positive_iff x hb).mpr h
    rw [finrank_euclideanSpace_fin] at e
    exact hr.not_ge e
  push Not at hneg
  obtain ⟨u,hu,hle⟩ := hneg
  have he := ricci_nonneg hk x hb u
  rw [metricRicciAt_apply_eq_ricciTensor] at he
  let l := (g.inner x u).toLinearMap
  let L := l.prod (l.comp (J x))
  have hh : ¬ Function.Injective L := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ Module.finrank ℝ (ℝ × ℝ) at h
    simp [Module.finrank_prod] at h
    omega
  rw [injective_iff_map_eq_zero] at hh
  push Not at hh
  obtain ⟨v,hv,hv'⟩ := hh
  refine ⟨u,v,hu,hv',congrArg Prod.fst hv,congrArg Prod.snd hv,?_⟩
  exact (hk.ricci_null_iff x hb u).mp (le_antisymm hle he) _ _ _

omit [ConnectedSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem Sphere.Ray.BisectionalNullRay.orthogonal (h : Sphere.Ray.BisectionalNullRay g J x) :
    OrthogonalNull g J x := by
  obtain ⟨u,v,hu,hv,h₁,h₂,h₃,_⟩ := h
  refine ⟨u,v,?_,hv,h₁,h₂,h₃⟩
  intro e
  simp [e] at hu

/-- This includes the flat case. No hypothesis on the Ricci kernel is needed. -/
theorem AncientFlow.KappaSolution.orthogonal_null_four (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n = 4) {t : ℝ} (ht : t ≤ 0) (x : M) :
    OrthogonalNull (F.S.metric t) J x := by
  by_cases hp : ∀ y, ComplexEuclidean F J y
  · exact orthogonal_null_of_rank_drop (hs.kahler _ ht) (hs.bk _ ht x) (by omega)
      (by rw [Backward.rank_zero_of_euclidean (hp x) ht]; omega)
  exact (Backward.null_ray_at_of_noncompact_four hs hn hd hp ht x).orthogonal

/-- Positivity of the orthogonal bisectional curvature at just one
spacetime point forces the complex surface to be compact. -/
theorem AncientFlow.KappaSolution.compact_of_positive_orthogonal_four (hs : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t ≤ 0) {x : M}
    (hp : ∀ u v : TangentSpace (𝓡 n) x, u ≠ 0 → v ≠ 0 →
      (F.S.metric t).inner x u v = 0 → (F.S.metric t).inner x u (J x v) = 0 →
      0 < bisec (paperRm (F.S.metric t) x) (J x) u v) : CompactSpace M := by
  by_contra hn
  obtain ⟨u,v,hu,hv,h₁,h₂,h₃⟩ := hs.orthogonal_null_four hn hd ht x
  exact (hp u v hu hv h₁ h₂).ne' h₃

end AncientKRF
end
