import KRFRank.FixedDownhill

/-! # The Hessian on the returning subspace of a rotation -/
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



attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

def ReturnSign (G : SmoothRiemannianMetric I₁ M) (x : M) (t σ : ℝ) : Prop :=
  ∀ (v : Tw x) (a : ℝ), v ≠ 0 → Weight G x v a → Real.cos (a*t) = 1 → 0 ≤ σ*a

omit [NeZero n] in
theorem ReturnSign.projector (hw : ReturnSign G x t σ) (hk : IsKahler G J) (hb : StrictBK G J)
    (hs : gradientRicciSoliton G f 1) (hn : σ ≠ 0) (hx : gradFun G f x = 0) :
    let W := fixedModel (action hk f t) x
    ∃ P : W →L[ℝ] W, (∀ u, P (P u) = P u) ∧ (∀ u, Weight G x (P u : Eu) 0) ∧
      ∀ v : W, P v = 0 → v ≠ 0 → 0 < hessFun G (signed σ f) x (v:Eu) (v:Eu) := by
  intro W
  let Z := weightSpace G x 0
  obtain ⟨B,hB⟩ := exists_projector G Z
  let F : Eu →ₗ[ℝ] Eu := B
  have hF (v : Eu) : F v ∈ W := by
    change (mfderiv I₁ I₁ (action hk f t) x (B v) : Eu) = (B v:Eu)
    rw [(weight_mem.mp (hB v).1).linearization hk hs hx,zero_mul,Real.cos_zero,Real.sin_zero,
      one_smul,zero_smul,add_zero]
  let L := (F.domRestrict W).codRestrict W (fun v => hF v)
  refine ⟨L.toContinuousLinearMap,fun u => ?_,fun u => weight_mem.mp (hB u.val).1,fun v hv hv' => ?_⟩
  · apply Subtype.ext
    change B (B u.val) = B u.val
    by_contra he
    have ha := G.pos x _ (sub_ne_zero.mpr he)
    rw [map_sub (G.inner x),sub_apply,(hB (B u.val)).2 _ (Z.sub_mem (hB _).1 (hB _).1),
      sub_self] at ha
    exact lt_irrefl _ ha
  obtain ⟨e,r,he,hr⟩ := weight_basis hk hb x
  have hpos (i : Fin Rk) (hi : G.inner x (e i) v.val ≠ 0) : 0 ≤ σ * r i := by
    apply hw _ _ (e.ne_zero i) (hr i)
    have h₁ : G.inner x v.val (e i) ≠ 0 := by rw [G.symm]; exact hi
    have ht := (hr i).spin_angle (hk := hk) (t := t) (θ := 0) hs hx
      (by rw [Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]; exact v.property) h₁
    rwa [sub_zero] at ht
  rw [signed_hess,hess_weight_sum hs he hr,Finset.mul_sum]
  apply Finset.sum_pos'
  · intro i _
    by_cases hi : G.inner x (e i) v.val = 0
    · rw [hi]; simp
    rw [← mul_assoc]
    exact mul_nonneg (hpos i hi) (sq_nonneg _)
  have hex : ∃ i, G.inner x (e i) v.val ≠ 0 := by
    by_contra! hz
    apply hv'
    apply Subtype.ext
    change (v.val : Tw x) = 0
    exact (orth_coordinates e he v.val).symm.trans (by simp [hz])
  obtain ⟨i,hi⟩ := hex
  have hh : r i ≠ 0 := by
    intro hz
    have hem : Weight G x (e i) 0 := by rw [← hz]; exact hr i
    have hc := (hB v.val).2 _ (weight_mem.mpr hem)
    have h₀ : B v.val = 0 := congrArg (fun z : W => z.val) hv
    rw [h₀,map_zero,zero_apply,G.symm] at hc
    exact hi hc.symm
  refine ⟨i,Finset.mem_univ i,?_⟩
  rw [← mul_assoc]
  exact mul_pos (lt_of_le_of_ne' (hpos i hi) (mul_ne_zero hn hh)) (sq_pos_of_ne_zero hi)



end Soliton
end AncientKRF
end
