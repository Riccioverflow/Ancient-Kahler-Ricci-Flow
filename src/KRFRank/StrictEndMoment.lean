import KRFRank.EndBound

/-! # Uniform bound for the final inverse moment with a strict trace margin -/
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



theorem pole_margin {G D X q c : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hg : G ≤ 2*r*X) (hd : 2*d*r - X - G + c ≤ D)
    (hq : 0 < q) (he : q*(X+ε) = 1) (j : ℕ) (hj : d = j+1) :
    c*q^d ≤ (1+2*r)*q^j + q^d*(D - d*q*G) := by
  have hi := pole_algebra (D := D-c) hr hε hg (le_sub_iff_add_le.mpr hd) hq he j
  subst d
  have hp : 0 ≤ 2*r*((j:ℝ)+1)*ε*q^(j+2) := by positivity
  rw [Nat.cast_succ] at hi ⊢
  linear_combination hi + hp

theorem EndEstimate.tight (h : EndEstimate g f σ a r d)
    {c : ℝ} (hc : 0 < c)
    (ht : ∀ x, 2*d*r - σ*(f x - a) - gradSq g f x + c ≤ σ * ΔG g f x) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → endMoment g f σ a ε d ≤ C := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h.rank.ne'
  obtain ⟨C,hC⟩ := h.bounded j (by omega)
  refine ⟨(1+2*r)*C/c,fun ε hε => ?_⟩
  obtain ⟨hi,hz⟩ := endPole_zero g h.sign (fun y => (h.den hε y).ne') d
  have h₀ := (h.integrable hε d).const_mul c
  have h₁ := (h.integrable hε j).const_mul (1+2*r)
  have hh := integral_mono h₀ (h₁.add hi) (fun x =>
    pole_margin h.speed hε (h.gradient x) (ht x)
      (inv_pos.mpr (h.den hε x)) (inv_mul_cancel₀ (h.den hε x).ne') j hj)
  simp only [Pi.add_apply] at hh
  rw [integral_add h₁ hi,hz,add_zero,integral_const_mul,integral_const_mul] at hh
  rw [le_div_iff₀ hc,mul_comm]
  have hr := h.speed
  exact hh.trans (mul_le_mul_of_nonneg_left (hC ε hε) (by positivity))

end AncientKRF.Soliton
end
