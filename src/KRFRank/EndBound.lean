import KRFRank.EndCompare

/-! # Uniform bounds on the regularized moments at one end -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.Soliton
open EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)



variable {σ a ε r : ℝ} {d : ℕ}


theorem EndEstimate.bounded (h : EndEstimate g f σ a r d) (j : ℕ) (hj : j < d) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → endMoment g f σ a ε j ≤ C := by
  induction j with
  | zero =>
    refine ⟨∫ _x : M, (1 : ℝ) ∂μg g,fun ε _ => ?_⟩
    simp only [endMoment,pow_zero,le_refl]
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih (by omega)
    have hr := h.speed
    have hj' : (j:ℝ) + 1 < d := by exact_mod_cast hj
    have hd : 0 < 2*r*((d:ℝ)-(j+1)) := mul_pos (by positivity) (sub_pos.mpr hj')
    refine ⟨((1+2*r)*C)/(2*r*((d:ℝ)-(j+1))),fun ε hε => ?_⟩
    rw [le_div_iff₀ hd,mul_comm]
    have hn := mul_nonneg (show 0 ≤ 2*r*((j:ℝ)+1)*ε by positivity) (h.nonneg hε (j+2))
    exact (le_add_of_nonneg_right hn).trans ((h.compare hε j).trans
      (mul_le_mul_of_nonneg_left (hC ε hε) (by positivity)))

theorem EndEstimate.last (h : EndEstimate g f σ a r d) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε * endMoment g f σ a ε (d+1) ≤ C := by
  have hd := h.rank
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  subst d
  obtain ⟨C,hC⟩ := h.bounded j (by omega)
  have hr := h.speed
  have hs : 0 < 2*r*((j:ℝ)+1) := by positivity
  refine ⟨((1+2*r)*C)/(2*r*((j:ℝ)+1)),fun ε hε => ?_⟩
  have hi := h.compare hε j
  rw [Nat.cast_succ,sub_self,mul_zero,zero_mul,zero_add] at hi
  rw [le_div_iff₀ hs,mul_comm,← mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left (hC ε hε) (by positivity))

end AncientKRF.Soliton
end
