import KRFRank.EndPole

/-! # Comparing adjacent inverse moments at a critical level -/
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


structure EndEstimate (g : SmoothRiemannianMetric I M) (f : C^∞⟮I,M;ℝ⟯)
    (σ a r : ℝ) (d : ℕ) : Prop where
  sign : σ^2 = 1
  speed : 0 < r
  rank : 0 < d
  range : ∀ x, 0 ≤ σ * (f x - a)
  gradient : ∀ x, gradSq g f x ≤ 2 * r * (σ * (f x - a))
  laplacian : ∀ x, 2 * d * r - σ * (f x - a) - gradSq g f x ≤ σ * ΔG g f x

theorem pole_algebra {G D X q : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hg : G ≤ 2*r*X) (hd : 2*d*r - X - G ≤ D)
    (hq : 0 < q) (he : q*(X+ε) = 1) (j : ℕ) :
    2*r*((d:ℝ)-(j+1))*q^(j+1) + 2*r*(j+1)*ε*q^(j+2) ≤
      (1+2*r)*q^j + q^(j+1)*(D - (j+1)*q*G) := by
  have h₁ : 2*r*((d:ℝ)-(j+1)) + 2*r*(j+1)*ε*q ≤
      (1+2*r)*(X+ε) + (D - (j+1)*q*G) := by
    have h₂ : 0 ≤ (1+2*r)*ε := by positivity
    linear_combination hd + (1+(j+1:ℝ)*q) * hg + h₂ + (2*r*((j:ℝ)+1)) * he
  have h₄ : q^(j+1)*(X+ε) = q^j := by rw [pow_succ,mul_assoc,he,mul_one]
  linear_combination q^(j+1) * h₁ + (1+2*r) * h₄

omit [CompactSpace M] [T2Space M] in
theorem EndEstimate.den (h : EndEstimate g f σ a r d) (hε : 0 < ε) (x : M) :
    0 < σ*(f x - a) + ε := add_pos_of_nonneg_of_pos (h.range x) hε

theorem EndEstimate.integrable (h : EndEstimate g f σ a r d) (hε : 0 < ε) (j : ℕ) :
    Integrable (fun x => endPole σ a ε f x ^ j) (μg g) := by
  have hs : Smooth (fun x => endPole σ a ε f x ^ j) :=
    fun x => (along_endPole g (fun y => (h.den hε y).ne') x j).smooth x
  exact int_of_cont g hs.continuous

def endMoment (g : SmoothRiemannianMetric I M) (f : M → ℝ) (σ a ε : ℝ) (j : ℕ) : ℝ :=
  ∫ x, endPole σ a ε f x ^ j ∂μg g

theorem EndEstimate.nonneg (h : EndEstimate g f σ a r d) (hε : 0 < ε) (j : ℕ) :
    0 ≤ endMoment g f σ a ε j :=
  integral_nonneg fun x => pow_nonneg (inv_pos.mpr (h.den hε x)).le _

theorem EndEstimate.compare (h : EndEstimate g f σ a r d) (hε : 0 < ε) (j : ℕ) :
    2*r*((d:ℝ)-(j+1))*endMoment g f σ a ε (j+1) +
      2*r*(j+1)*ε*endMoment g f σ a ε (j+2) ≤ (1+2*r)*endMoment g f σ a ε j := by
  obtain ⟨hi,hz⟩ := endPole_zero g h.sign (fun y => (h.den hε y).ne') (j+1)
  have h₀ := (h.integrable hε (j+1)).const_mul (2*r*((d:ℝ)-(j+1)))
  have h₁ := (h.integrable hε (j+2)).const_mul (2*r*(j+1)*ε)
  have h₂ := (h.integrable hε j).const_mul (1+2*r)
  have hh := integral_mono (h₀.add h₁) (h₂.add hi) (fun x => by
    simp only [Pi.add_apply,Nat.cast_add,Nat.cast_one]
    exact pole_algebra h.speed hε (h.gradient x) (h.laplacian x)
      (inv_pos.mpr (h.den hε x)) (inv_mul_cancel₀ (h.den hε x).ne') j)
  simp only [Pi.add_apply] at hh
  rw [integral_add h₀ h₁,integral_add h₂ hi,hz,add_zero,integral_const_mul,
    integral_const_mul,integral_const_mul] at hh
  exact hh

end AncientKRF.Soliton
end
