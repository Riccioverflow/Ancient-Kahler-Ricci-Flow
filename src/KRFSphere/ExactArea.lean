import KRFSphere.LeviMetric
import KRFSphere.Exact

/-! # Exact target forms and the sign of an oriented two-frame -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative)

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {q : SmoothRiemannianMetric 𝓘(ℝ,E) M} {B : TangentJ 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₁" => 𝓘(ℝ,E)

def Exact (q : SmoothRiemannianMetric I₁ M) (B : TangentJ I₁ M) : Prop :=
  ∃ α : DifferentialForm I₁ M 1, ∀ x v w,
    exteriorDerivative α x ![v,w] = q.inner x (B x v) w

theorem of_strict [FiniteDimensional ℝ E] [T2Space M] {g : SmoothRiemannianMetric I₁ M} {ρ : M → ℝ}
    (hk : IsKahler g B) (hρ : StrictPSH g B ρ) : ∃ q, Exact q B := by
  obtain ⟨q,hq⟩ := hρ.levi_metric hk
  obtain ⟨α,hα⟩ := levi_primitive hk hρ.smooth
  exact ⟨q,α,fun x v w => (hα x v w).trans (hq x _ _).symm⟩

theorem Exact.diagonal (h : Exact q B) (x : M) (v : TangentSpace I₁ x) :
    q.inner x (B x v) v = 0 := by
  obtain ⟨α,hα⟩ := h
  rw [← hα]
  exact (exteriorDerivative α x).map_eq_zero_of_eq ![v,v]
    (show (![v,v] : Fin 2 → TangentSpace I₁ x) 0 = ![v,v] 1 from rfl)
    (by decide : (0:Fin 2) ≠ 1)

theorem Exact.skew (h : Exact q B) (x : M) (v w : TangentSpace I₁ x) :
    q.inner x (B x w) v = -q.inner x (B x v) w := by
  have h' := h.diagonal x (v+w)
  simp only [map_add,add_apply,h.diagonal] at h'
  linarith

theorem Exact.rotate (h : Exact q B) {x : M} (D : ℂ →L[ℝ] TangentSpace I₁ x)
    (hh : 0 < q.inner x (B x (D 1)) (D Complex.I)) {w : ℂ} (hw : w ≠ 0) :
    0 < q.inner x (B x (D w)) (D (w * Complex.I)) := by
  have h₁ : w = w.re • (1:ℂ) + w.im • Complex.I := by simp [Complex.real_smul]
  have h₂ : w * Complex.I = w.re • Complex.I - w.im • (1:ℂ) := by
    calc
      _ = (w.re • (1:ℂ) + w.im • Complex.I) * Complex.I := congrArg (· * Complex.I) h₁
      _ = _ := by rw [add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,Complex.I_mul_I,
                    smul_neg,sub_eq_add_neg]
  have h₃ : 0 < w.re^2 + w.im^2 := by
    simpa [Complex.normSq_apply,sq] using Complex.normSq_pos.mpr hw
  rw [h₂,congrArg D h₁]
  simp only [map_sub,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h.diagonal,
    h.skew x (D 1) (D Complex.I)]
  linarith only [mul_pos h₃ hh]

end AncientKRF.Sphere.Dolbeault
end
