import KRFRank.ThreeSlots

/-! # Differentiating Kähler curvature along stationary vector fields -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

omit [BoundarylessManifold I M] in
theorem derivative_paper {γ : ℝ → M} (hγ : ContMDiff Iᵣ I ∞ γ) {s : ℝ}
    {A B C L : ∀ t, TangentSpace I (γ t)}
    (ha : Stationary g γ A s) (hb : Stationary g γ B s)
    (hc : Stationary g γ C s) (hl : Stationary g γ L s) :
    HasDerivAt (fun t => paperRm g (γ t) (A t) (B t) (C t) (L t))
      (-dRm g (γ s) (mfderiv Iᵣ I γ s (1:ℝ)) (A s) (B s) (C s) (L s)) s := by
  let W := ![A,B,C,L]
  have hh (i : Fin 4) : Stationary g γ (W i) s := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hl
  have he (t : ℝ) : (fun i => W i t) = vec4 (I := I) (A t) (B t) (C t) (L t) := by
    funext i; fin_cases i <;> rfl
  have hd := stationary_derivative (metricRm04 g) hγ W hh
  simp only [he] at hd
  exact hd.neg

omit [I.Boundaryless] [BoundarylessManifold I M]

theorem dRm_smul (g : SmoothRiemannianMetric I M) (x : M) (p : TangentSpace I x)
    (r : ℝ) (u v z w : TangentSpace I x) :
    dRm g x p (r • u) v z w = r * dRm g x p u v z w := by
  let V := vec5 (I := I) p u v z w
  have h₀ (t) : Function.update V 1 t = vec5 (I := I) p t v z w := by
    funext i; fin_cases i <;> rfl
  have h := (metricNabla0S g (metricRm04 g) x).map_update_smul V 1 r u
  rw [h₀,h₀,smul_eq_mul] at h
  rw [dRm_eq_vec,dRm_eq_vec]
  exact h

theorem dRm_add (g : SmoothRiemannianMetric I M) (x : M) (p : TangentSpace I x)
    (u a v z w : TangentSpace I x) : dRm g x p (u+a) v z w = dRm g x p u v z w + dRm g x p a v z w := by
  let V := vec5 (I := I) p u v z w
  have h₀ (t) : Function.update V 1 t = vec5 (I := I) p t v z w := by
    funext i; fin_cases i <;> rfl
  have h := (metricNabla0S g (metricRm04 g) x).map_update_add V 1 u a
  rw [h₀,h₀,h₀] at h
  rw [dRm_eq_vec,dRm_eq_vec,dRm_eq_vec]
  exact h

end AncientKRF.TwoPlanes
end
