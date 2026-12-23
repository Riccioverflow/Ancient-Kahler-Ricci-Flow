import KRFRank.OrderedAlternative

/-! # A smooth local orthonormal frame with prescribed rotation weights at the center -/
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

structure AdaptedFrame (g : SmoothRiemannianMetric Iₙ M) (p : M)
    (e : Module.Basis (Fin n) ℝ (TangentSpace Iₙ p))
    (U : Set M) (Z : Fin n → ∀ x : M, TangentSpace Iₙ x) : Prop where
  opened : IsOpen U
  point : p ∈ U
  smooth : ∀ i, ContMDiffOn Iₙ ((Iₙ).prod 𝓘(ℝ,Eu)) ∞
    (fun y => (⟨y,Z i y⟩ : TangentBundle Iₙ M)) U
  atCenter : ∀ i, Z i p = e i
  expansion : ∀ x ∈ U, ∀ v : TangentSpace Iₙ x,
    ∑ i, (g.inner x v (Z i x))^2 = g.inner x v v

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

omit [T2Space M] in
theorem adapted [NeZero n] (hw : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) :
    ∃ U Z, AdaptedFrame g p e U Z := by
  let : RiemannianBundle (TangentSpace Iₙ : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle Iₙ ∞ Eu (TangentSpace Iₙ : M → Type _) :=
    ⟨g.inner,g.contMDiff,fun _ _ _ => rfl⟩
  have ho : Orthonormal ℝ (fun i => e i) := orthonormal_iff_ite.mpr hw
  obtain ⟨U,hU,hp,Z,hs,hz,he⟩ :=
    exists_contMDiff_orthonormal_sections (V := TangentSpace Iₙ) (I := Iₙ) (F := Eu)
      (m := ∞) p (fun i => e i) ho
  refine ⟨U,Z,hU,hp,hs,he,?_⟩
  intro x hx v
  have hd : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace Iₙ x) := by
    change Fintype.card (Fin n) = Module.finrank ℝ Eu
    simp
  have hb := ((hz x hx).linearIndependent.span_eq_top_of_card_eq_finrank hd).ge
  have h := (OrthonormalBasis.mk (hz x hx) hb).sum_inner_mul_inner v v
  rw [OrthonormalBasis.coe_mk] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  change g.inner x v (Z i x) ^ 2 = g.inner x v (Z i x) * g.inner x (Z i x) v
  rw [g.symm x (Z i x) v,pow_two]

section
variable {U : Set M} {Z : Fin n → ∀ x : M, TangentSpace (𝓡 n) x}

def components (g : SmoothRiemannianMetric Iₙ M) (f : C^∞⟮Iₙ,M;ℝ⟯)
    (Z : Fin n → ∀ x : M, TangentSpace Iₙ x) (x : M) : Eu :=
  WithLp.toLp 2 (fun i => g.inner x (gradFun g f x) (Z i x))

omit [T2Space M] in
theorem AdaptedFrame.square (h : AdaptedFrame g p e U Z) (f : C^∞⟮Iₙ,M;ℝ⟯)
    {x : M} (hx : x ∈ U) : ‖components g f Z x‖^2 = gradSq g f x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact h.expansion x hx (gradFun g f x)

omit [T2Space M] in
theorem AdaptedFrame.components_smooth (h : AdaptedFrame g p e U Z)
    (f : C^∞⟮Iₙ,M;ℝ⟯) : ContMDiffOn Iₙ Iₙ ∞ (components g f Z) U := by
  let L : (Fin n → ℝ) ≃L[ℝ] Eu :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
  let K (x : M) (i : Fin n) := g.inner x (gradFun g f x) (Z i x)
  have hs : ContMDiffOn Iₙ 𝓘(ℝ, Fin n → ℝ) ∞ K U := by
    refine contMDiffOn_pi_module_iff.mpr ?_
    intro i x hx
    have ht : ContMDiffAt Iₙ ((Iₙ).prod 𝓘(ℝ,ℝ)) ∞
        (fun y => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) y (K y i)) x :=
      ContMDiffAt.clm_bundle_apply₂ (E₁ := TangentSpace Iₙ) (E₂ := TangentSpace Iₙ)
        (E₃ := fun _ : M => ℝ) (b := id) (ψ := fun y => g.inner y)
        (v := fun y => gradFun g f y) (w := Z i)
        (g.contMDiff x) (gradientFun_smooth g f.contMDiff x)
        ((h.smooth i).contMDiffAt (h.opened.mem_nhds hx))
    exact (contMDiffAt_totalSpace_iff.mp ht).2.contMDiffWithinAt
  exact L.contDiff.contMDiff.comp_contMDiffOn hs

omit [T2Space M] in
theorem components_zero (Z : Fin n → ∀ x : M, TangentSpace Iₙ x)
    (hp : gradFun g f p = 0) : components g f Z p = 0 := by
  ext i
  change g.inner p (gradFun g f p) (Z i p) = 0
  rw [hp,map_zero]
  rfl

theorem AdaptedFrame.component_deriv (h : AdaptedFrame g p e U Z)
    (hp : gradFun g f p = 0) (v : TangentSpace Iₙ p) (i : Fin n) :
    (EuclideanSpace.proj i : Eu →L[ℝ] ℝ) (mfderiv Iₙ Iₙ (components g f Z) p v) = hessFun g f p v (e i) := by
  let L : Eu →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := ((h.components_smooth f).contMDiffAt
    (h.opened.mem_nhds h.point)).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt Iₙ 𝓘(ℝ,ℝ) L (components g f Z p) := L.differentiable.mdifferentiable _
  have hc := mfderiv_comp p hl hd
  rw [mfderiv_eq_fderiv,L.fderiv] at hc
  have he := (leviCivitaConnection_isMetricCompatible g).mvfderiv_inner v
    ((gradientFun_smooth g f.contMDiff).mdifferentiableAt (by simp) (x := p))
    (((h.smooth i).contMDiffAt (h.opened.mem_nhds h.point)).mdifferentiableAt (by simp))
  have hp' : gradientFun g f p = 0 := hp
  rw [h.atCenter,hp',map_zero] at he
  change (mfderiv Iₙ 𝓘(ℝ,ℝ) (L ∘ components g f Z) p v : ℝ) = _ at he
  rw [hc] at he
  rw [hessFun_eq_cov_grad g f.contMDiff]
  exact (show (EuclideanSpace.proj i : Eu →L[ℝ] ℝ) (mfderiv Iₙ Iₙ (components g f Z) p v) =
    g.inner p (leviCivitaConnection g (fun y => gradFun g f y) p v) (e i) + 0 from he).trans
      (add_zero _)

end
end AncientKRF.Soliton.Localization
end
