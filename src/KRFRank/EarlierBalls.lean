import KRFFactor.Balls

/-! # Lower bounds on both factors one parabolic time before a given slice -/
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


omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M] in
theorem scalar_earlier (hi : F.IsTypeI) :
    ∃ A > (0:ℝ), ∀ t ≤ 0, ∀ r > (0:ℝ), ∀ x,
      metricScalarAt (F.S.metric (t-r^2)) x ≤ A / r^2 := by
  obtain ⟨C,hC,b⟩ := hi
  refine ⟨(n:ℝ)^2*C+1,by positivity,fun t ht r hr x => ?_⟩
  have ht' : t-r^2 ≤ 0 := (sub_le_self _ (sq_nonneg _)).trans ht
  apply (scalar_le_norm _ x).trans
  rw [finrank_euclideanSpace_fin]
  have hu : r^2 ≤ 1 + |t-r^2| := by rw [abs_of_nonpos ht']; linarith
  have hv := (b _ ht' x).trans (div_le_div_of_nonneg_left hC.le (by positivity) hu)
  rw [add_div,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

/-- Only the product has a noncollapsing hypothesis. -/
theorem earlier_balls
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    (nc : ∀ t ≤ 0, SliceNoncollapsed ((F.S.metric t).prod (G.S.metric t)) κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ c > (0:ℝ), ∃ d > (0:ℝ),
      ∀ t ≤ 0, ∀ r > (0:ℝ), ∀ p : M, ∀ q : X,
      ENNReal.ofReal c * ENNReal.ofReal (δ*r)^n ≤ vol (F.S.metric (t-r^2)) p (δ*r) ∧
      ENNReal.ofReal d * ENNReal.ofReal (δ*r)^m ≤ vol (G.S.metric (t-r^2)) q (δ*r) := by
  obtain ⟨A,hA,a⟩ := scalar_earlier hi
  obtain ⟨B,hB,b⟩ := scalar_earlier hi'
  let δ := min 1 (Real.sqrt (A+B))⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have hκ := (nc 0 le_rfl).1
  refine ⟨δ,hd,min_le_left _ _,κ / unitVol m,div_pos hκ (unitVol_pos _),
    κ / unitVol n,div_pos hκ (unitVol_pos _),?_⟩
  intro t ht r hr p q
  have ht' : t-r^2 ≤ 0 := (sub_le_self _ (sq_nonneg _)).trans ht
  have he : A / r^2 + B / r^2 ≤ 1/(δ*r)^2 := by
    have hp : 0 < A+B := by positivity
    have hiδ : δ^2 ≤ (A+B)⁻¹ := by
      have hu := pow_le_pow_left₀ hd.le (min_le_right 1 (Real.sqrt (A+B))⁻¹) 2
      rwa [inv_pow,Real.sq_sqrt hp.le] at hu
    rw [← add_div,mul_pow,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hiδ hp.le).trans_eq (mul_inv_cancel₀ hp.ne')) (sq_nonneg _)
  have hh := factor_bounds _ _ (F.complete _ ht') (G.complete _ ht')
    (ricci_lower (hk _ ht') (hb _ ht')) (ricci_lower (hk' _ ht') (hb' _ ht')) (nc _ ht')
    p q (mul_pos hd hr) (fun x _ y _ => (add_le_add (a t ht r hr x) (b t ht r hr y)).trans he)
  simpa only [finrank_euclideanSpace_fin] using hh

end AncientKRF.Factor
end
