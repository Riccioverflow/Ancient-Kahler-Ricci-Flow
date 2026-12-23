import KRFRank.FourthCorrection

/-! # Only the fastest of the three endpoint speeds can give this second connection -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}

variable {H : FastSlice h p q r} {y : M}
open Newton
variable {c d k l s : ℝ}
variable {P Q z : M} {L B : ℝ}
variable [SigmaCompactSpace M] {S : Finset M}

omit [SigmaCompactSpace M] in
theorem SixEnds.away_second (E : SixEnds H P Q x σ t L B)
    (hm : Q ∈ fixedComponent (action h.kahler f (2*Real.pi/B)) P)
    (hy : gradFun G f y = 0) (hp : y ≠ P) (hq : y ≠ Q) : Away E y := by
  obtain ⟨_,_,hl⟩ := E.second_end hm
  intro s hs ht hh
  rcases hs with e|e
  · exact ht.ne (hl.symm.trans e.symm)
  subst s
  exact hq (E.fast_unique E.large E.first.right E.upper E.gap_pos hm hy (E.left_strict hp) hh)

theorem SixEnds.no_second (E : SixEnds H P Q x σ t L B) :
    Q ∉ fixedComponent (action h.kahler f (2*Real.pi/B)) P := by
  classical
  intro hm
  obtain ⟨hr,_,_⟩ := E.second_end hm
  have hm' : P ∈ fixedComponent (action h.kahler f (2*Real.pi/(r-L))) Q := by
    rw [show r-L = B by linarith only [hr]]
    exact fixed_flip (action_fixed h.kahler E.lower _) hm
  obtain ⟨S,hS,h₀⟩ := H.strict_correction E.dim t
  have hp := (hS P).mpr ⟨E.lower,E.left_ne⟩
  have hq := (hS Q).mpr ⟨E.upper,E.right_ne⟩
  have he : 3-f Q = -(3-f P) := by
    apply mul_left_cancel₀ E.nonzero
    linarith only [E.first_value,E.last_value,hr]
  have hd : coeff G Q 3 = -(coeff G P 3) := by
    rw [E.last.product,E.first.product,hr]
    ring
  let F := fun y => fourthCorrection t (3-f y) (coeff G y 3)
  have h₁ : F P + F Q = 0 := by
    unfold F fourthCorrection
    rw [he,hd]
    ring
  have h₂ : ∑ y ∈ (S.erase P).erase Q, F y = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨hy₂,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy₁,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy,hf⟩ := (hS y).mp hy
    have hf' := E.core_square hy (E.left_strict hy₁) (E.right_strict hy₂) hf
      (E.away_second hm hy hy₁ hy₂) (E.reverse.away_second hm' hy hy₂ hy₁)
    unfold F fourthCorrection
    rw [show (3-f y)^4 = ((3-f y)^2)^2 by ring,hf',show (4*t^2)^2 - 4*t^2*(4*t^2) = 0 by ring,
      zero_div]
  change ∑ y ∈ S, F y < 0 at h₀
  rw [sum_two hp hq E.ne,h₁,h₂,zero_add] at h₀
  exact lt_irrefl _ h₀


end Soliton
end AncientKRF
end
