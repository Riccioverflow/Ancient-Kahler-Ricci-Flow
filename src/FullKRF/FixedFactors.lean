import FullKRF.StripInverse

/-! # Lemma 2.13 for two fixed models and arbitrary basepoints -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {P : RealPresentation G} {Q : RealPresentation H}
    {x : M} {y : N} {p : P.V} {q : Q.V} {ε r s : ℝ}
    {C : PointedComparison G x H y ε}

/-- The dimension controls both compact diameters before the models are chosen. -/
def compactWidth (n : ℕ) : ℝ := Real.sqrt (2*(n:ℝ)) * Real.pi

theorem compactWidth_nonneg (n : ℕ) : 0 ≤ compactWidth n := by
  unfold compactWidth
  positivity

omit [T2Space M] in
theorem RealPresentation.width (P : RealPresentation G) (a b : P.N.X) :
    P.N.d a b ≤ compactWidth n := by
  have hk : (P.k:ℝ) ≤ n := by exact_mod_cast (show P.k ≤ n by have := P.dim; omega)
  apply (P.N.d_bounded a b).trans
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  apply Real.sqrt_le_sqrt
  linarith

theorem strip_threshold (n : ℕ) {R η : ℝ} (hr : 0 < R) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e →
      (n:ℝ)*ε ≤ 1/2 ∧ 2*((n:ℝ)*ε) ≤ η ∧
      compactWidth n + 6*(compactWidth n+R) ≤ ε⁻¹-ε := by
  let S := compactWidth n + 6*(compactWidth n+R)
  have hw := compactWidth_nonneg n
  have hS : 0 ≤ S := by unfold S; positivity
  let t := S + 2*n + 2*n/η + 1
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t⁻¹,by positivity,?_⟩
  intro ε hp he
  have h : t ≤ ε⁻¹ := by simpa using one_div_le_one_div_of_le hp he
  unfold t at h
  have h₁ : 2*(n:ℝ)/η ≤ ε⁻¹ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₂ : 0 ≤ 2*(n:ℝ)/η := by positivity
  have h₃ : 2*(n:ℝ) ≤ ε⁻¹ := by linarith
  have h₄ : S+1 ≤ ε⁻¹ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₅ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp h₁) hp.le
  have h₆ := mul_le_mul_of_nonneg_right h₃ hp.le
  have h₇ := mul_le_mul_of_nonneg_right (show 1 ≤ ε⁻¹ by linarith) hp.le
  rw [mul_right_comm ε⁻¹ η ε,inv_mul_cancel₀ hp.ne'] at h₅
  rw [inv_mul_cancel₀ hp.ne'] at h₆ h₇
  change _ ∧ _ ∧ S ≤ _
  exact ⟨by linarith,by linarith,by linarith⟩

theorem RealPresentation.pair_of_close (P : RealPresentation G) (Q : RealPresentation H)
    {R : ℝ} (hr : 0 < R) (h : RealClose G x H y ε)
    (hs : (n:ℝ)*ε ≤ 1/2)
    (hε : compactWidth n+6*(compactWidth n+R) ≤ ε⁻¹-ε) :
    ∃ (a : P.N.total P.m) (b : Q.N.total Q.m),
      Nonempty (RealFactor.StripPair P.N Q.N a b R (1+2*((n:ℝ)*ε))) := by
  obtain ⟨a,ha⟩ := P.surj x
  obtain ⟨b,hb⟩ := Q.surj y
  obtain ⟨C,he⟩ := h
  exact ⟨a,b,StripLift.pair C ha hb P.width Q.width (compactWidth_nonneg n) hr hε he hs⟩

/-- Lemma 2.13 for two fixed presentations, uniformly in the basepoints.
No compactness of the quotient and no prescribed ordering of chart radii is needed. -/
theorem lemma_2_13_fixed (P : RealPresentation G) (Q : RealPresentation H) :
    ∃ e : ℝ, 0 < e ∧ ∀ (x : M) (y : N) (ε : ℝ), ε ≤ e →
      RealClose G x H y ε → P.N.Isometric Q.N := by
  by_contra! hn
  have h : P.N.HasStrips Q.N P.m Q.m := by
    intro R hr η hη
    obtain ⟨e,hp,he⟩ := strip_threshold n hr hη
    obtain ⟨x,y,ε,hε,hc,_⟩ := hn e hp
    have h₀ : 0 < ε := hc.choose.positive
    obtain ⟨hs,hl,hu⟩ := he ε h₀ hε
    obtain ⟨a,b,U⟩ := P.pair_of_close Q hr hc hs hu
    exact ⟨a,b,1+2*((n:ℝ)*ε),by positivity,by linarith,U⟩
  obtain ⟨_,_,_,_,_,hno⟩ := hn 1 one_pos
  exact hno (P.N.isometric_of_strips Q.N h)

end Paper
end AncientKRF
end
