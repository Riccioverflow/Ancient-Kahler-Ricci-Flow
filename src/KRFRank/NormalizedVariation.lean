import KRFRank.HodgeNormalization

/-! # Variation of the normalized metric with a time-slice Ricci potential -/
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


open TwoPlanes


open DifferentialGeometry.Geometry.Operator

omit [ConnectedSpace M] in
theorem TwoPlanes.RicciPotential.metric_deriv {T t : ℝ} (hT : 0 < T) (ht : t ≤ 0)
    {f : C^∞⟮𝓡 n,M;ℝ⟯} (hf : RicciPotential (F.S.metric t) J f (2/(T-t)))
    (x : M) (v w : TangentSpace (𝓡 n) x) :
    HasDerivWithinAt (fun s => (F.S.metric s).inner x v w / (T-s))
      (-(hessFun (F.S.metric t) f x v w + hessFun (F.S.metric t) f x (J x v) (J x w)) /
        (T-t)) (Iic 0) t := by
  have hd : HasDerivWithinAt (fun s => (F.S.metric s).inner x v w)
      (-2 * ricciTensor (F.S.metric t) x v w) (Iic 0) t := by
    simpa only [metricRicciAt_apply_eq_ricciTensor] using F.equation t ht x v w
  have hs : HasDerivAt (fun s => T-s) (-1) t := by
    have h := (hasDerivAt_const t T).sub (hasDerivAt_id' t)
    rw [zero_sub] at h
    exact h
  have hp : 0 < T-t := by linarith
  apply (hd.div hs.hasDerivWithinAt hp.ne').congr_deriv
  rw [neg_mul,hf x v w]
  field_simp
  ring

/-- The same constant T governs every time slice. The potentials here can
be chosen separately at each time. -/
def TwoPlanes.NormalizedSurface (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (T : ℝ) : Prop :=
  0 < T ∧ ∀ t : ℝ, t ≤ 0 →
    totalVolume F t = integratedDensity F 0 / 2 * (T-t)^2 ∧
    integratedScalar F t = integratedDensity F 0 * (T-t) ∧
    ∃ f : C^∞⟮𝓡 n,M;ℝ⟯, RicciPotential (F.S.metric t) J f (2/(T-t))

theorem AncientFlow.KappaSolution.normalized_four [CompactSpace M]
    (h : F.KappaSolution J κ) (hd : n = 4)
    (hz : ricciDiscriminant (F.S.metric 0) = 0) :
    ∃ T, NormalizedSurface F J T := by
  obtain ⟨T,hT,hq⟩ := h.normalization_four hd hz
  exact ⟨T,hT,fun t ht => ⟨(hq t ht).1,(hq t ht).2.1,(hq t ht).2.2.2⟩⟩

omit [ConnectedSpace M] in
theorem TwoPlanes.NormalizedSurface.variation {T : ℝ} (h : NormalizedSurface F J T)
    (hk : F.Kahler J) (hd : n = 4) {t : ℝ} (ht : t ≤ 0) :
    ∃ f : C^∞⟮𝓡 n,M;ℝ⟯, (∀ x, ΔG (F.S.metric t) f x = F.S.scalar t x - 2/(T-t)) ∧
      ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
        HasDerivWithinAt (fun s => (F.S.metric s).inner x v w / (T-s))
          (-(hessFun (F.S.metric t) f x v w + hessFun (F.S.metric t) f x (J x v) (J x w)) /
            (T-t)) (Iic 0) t := by
  obtain ⟨f,hf⟩ := (h.2 t ht).2.2
  exact ⟨f,hf.trace (hk t ht) (by simpa using hd),hf.metric_deriv (F := F) h.1 ht⟩

end AncientKRF
end
