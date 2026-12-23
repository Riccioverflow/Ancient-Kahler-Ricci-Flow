import KRFRank.LocalizationFrame

/-! # Invertibility and diagonal derivative of the gradient components -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton.Localization
open EntropyRigidity TwoPlanes

variable {n : ℕ}
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "Iₙ" => 𝓡 n

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 n) M} {J : TangentJ (𝓡 n) M}
  {f : C^∞⟮𝓡 n,M;ℝ⟯} {p : M} {d : Fin n → ℝ}
  {e : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {U : Set M} {Z : Fin n → ∀ x : M, TangentSpace (𝓡 n) x}

theorem AdaptedFrame.components_local (h : AdaptedFrame g p e U Z)
    (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (hn : ∀ v, Weight g p v 0 → v = 0) :
    IsLocalDiffeomorphAt Iₙ Iₙ ∞ (components g f Z) p := by
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_injective_mfderiv
    (h.components_smooth f) h.opened h.point rfl
  refine (injective_iff_map_eq_zero _).mpr (fun v hv => ?_)
  apply hn v
  have hz (i : Fin n) : hessFun g f p v (e i) = 0 := by
    rw [← h.component_deriv hp,hv]
    exact map_zero _
  have hz' (w : TangentSpace Iₙ p) : hessFun g f p v w = 0 := by
    rw [← e.sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul,hz,mul_zero,Finset.sum_const_zero]
  apply inner_ext_at g p
  intro w
  rw [inner_ricciSharp,map_smul,smul_apply,smul_eq_mul,sub_zero]
  simpa only [hz',add_zero] using hs p v w

theorem AdaptedFrame.eigen_derivative (h : AdaptedFrame g p e U Z)
    (ho : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, Weight g p (e i) (d i)) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (i : Fin n) :
    (mfderiv Iₙ Iₙ (components g f Z) p (e i) : Eu) =
      d i • EuclideanSpace.single i (1 : ℝ) := by
  apply PiLp.ext
  intro j
  change (EuclideanSpace.proj j : Eu →L[ℝ] ℝ) (mfderiv Iₙ Iₙ (components g f Z) p (e i)) =
    (d i • EuclideanSpace.single i (1 : ℝ)) j
  rw [h.component_deriv hp]
  have hd := hs p (e i) (e j)
  rw [← inner_ricciSharp,hw i,map_smul,smul_apply,smul_eq_mul,ho] at hd
  rw [PiLp.smul_apply,smul_eq_mul,PiLp.single_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true] at hd ⊢
    linarith only [hd]
  simp only [hij,ite_false,mul_zero,zero_add] at hd
  simpa [hij,Ne.symm hij] using hd


variable {D : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞}

structure GradientChart (g : SmoothRiemannianMetric Iₙ M) (f : C^∞⟮Iₙ,M;ℝ⟯)
    (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace Iₙ p)) (d : Fin n → ℝ)
    (D : PartialDiffeomorph Iₙ Iₙ Eu M ∞) : Prop where
  zero : (0 : Eu) ∈ D.source
  center : D 0 = p
  square : ∀ᶠ z in 𝓝 (0 : Eu), gradSq g f (D z) = ‖z‖^2
  deriv : ∀ i, (mfderiv Iₙ Iₙ D 0 (d i • EuclideanSpace.single i (1:ℝ)) : Eu) = (e i : Eu)

theorem gradient_chart [NeZero n] (ho : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, Weight g p (e i) (d i)) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (hn : ∀ v, Weight g p v 0 → v = 0) :
    ∃ D, GradientChart g f p e d D := by
  obtain ⟨U,Z,h⟩ := adapted ho
  have hi := h.components_local hs hp hn
  let D := hi.localInverse
  have hz := components_zero Z hp
  have h₀ : (0 : Eu) ∈ D.source := hz ▸ hi.localInverse_mem_source
  have hc : D 0 = p := (congrArg D hz.symm).trans (hi.localInverse_left_inv hi.localInverse_mem_target)
  refine ⟨D,h₀,hc,?_,?_⟩
  · have ht : Tendsto D (𝓝 (0:Eu)) (𝓝 p) := by
      have hl := (D.contMDiffOn_toFun.contMDiffAt (D.open_source.mem_nhds h₀)).continuousAt.tendsto
      rw [hc] at hl
      exact hl
    filter_upwards [ht (h.opened.mem_nhds h.point),D.open_source.mem_nhds h₀] with z hu hz'
    have he : components g f Z (D z) = z := hi.localInverse_right_inv hz'
    rw [← h.square f hu,he]
  intro i
  have hd := ((h.components_smooth f).contMDiffAt
    (h.opened.mem_nhds h.point)).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp p (hi.mdifferentiableAt_localInverse (by simp)) hd
  rw [hi.localInverse_eventuallyEq_left.mfderiv_eq,mfderiv_id] at h₁
  let L (x : Eu) : Eu →L[ℝ] Eu := mfderiv Iₙ Iₙ D x
  have he : L (components g f Z p) (mfderiv Iₙ Iₙ (components g f Z) p (e i)) = (e i : Eu) :=
    (congrArg (fun A => A (e i)) h₁.symm)
  have hd' := h.eigen_derivative ho hw hs hp i
  exact (congrArg₂ (fun z v => L z v) hz.symm hd'.symm).trans he

end AncientKRF.Soliton.Localization
end
