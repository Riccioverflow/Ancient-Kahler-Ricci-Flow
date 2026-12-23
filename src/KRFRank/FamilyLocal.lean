import KRFRank.FamilyLinear

/-! # Lower bounds on graph rank near the zero parameter -/
noncomputable section
open Bundle Manifold Filter Set Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] InnerProductSpace.complexToReal
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {Φ Ψ : Space F → M} {x : Space F} {a : M}
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
open DifferentialGeometry.Analysis.Calculus.MapConvergence

/-- A holomorphic family whose parameter derivatives span the target
along the central immersed curve. -/
structure DominatingChart (J : TangentJ I₁ M) (Φ : Space F → M) : Prop where
  regular : ContMDiff I₃ I₁ ∞ Φ
  holomorphic : ∀ x v, mfderiv I₃ I₁ Φ x (standard v) =
    J (Φ x) (mfderiv I₃ I₁ Φ x v)
  vertical : ∀ z, Surjective (vert (sprayLinear (E := E) Φ (z,0)))
  immersed : ∀ z, Injective (fun v : ℂ => sprayLinear (E := E) Φ (z,0) (v,0))

def RegularAtScale (A : Space F →L[ℝ] E) (r : ℝ) : Prop :=
  Surjective (vert A) ∧ ∀ p : ℂ →L[ℝ] F, ‖p‖ ≤ 1 →
    Injective (fun v : ℂ => A (v,r • p v))

omit [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem RegularAtScale.of_comp {A : Space F →L[ℝ] E} {L : E →L[ℝ] E} {r : ℝ}
    (h : RegularAtScale (L.comp A) r) (hl : Injective L) : RegularAtScale A r := by
  constructor
  · intro w
    obtain ⟨u,hu⟩ := h.1 (L w)
    exact ⟨u,hl hu⟩
  intro p hp u v huv
  exact h.2 p hp (congrArg L huv)

variable [FiniteDimensional ℝ F]
theorem DominatingChart.near (h : DominatingChart J Φ) (z : ℂ) :
    ∀ᶠ t : Space F × ℝ in 𝓝 ((z,0),0), RegularAtScale (sprayLinear (E := E) Φ t.1) t.2 := by
  let p : Space F := (z,0)
  let a := Φ p
  let c := extChartAt I₁ a ∘ Φ
  have ho : Φ ⁻¹' (extChartAt I₁ a).source ∈ 𝓝 p :=
    (h.regular p).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
  have he (y : Space F) (hy : y ∈ Φ ⁻¹' (extChartAt I₁ a).source) :
      ∃ L : E →L[ℝ] E, Bijective L ∧ fderiv ℝ c y = L.comp (sprayLinear (E := E) Φ y) := by
    have hx : Φ y ∈ chartLeviCivitaGoodSet (I := I₁) a := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source]; exact hy
    let L : E →L[ℝ] E := trivToE I₁ a (Φ y)
    let R : E →L[ℝ] E := trivFromE I₁ a (Φ y)
    have hl : LeftInverse R L := Parallel.from_to hx
    have hr : RightInverse R L := Parallel.to_from hx
    refine ⟨L,⟨hl.injective,hr.surjective⟩,ContinuousLinearMap.ext (fun v => ?_)⟩
    exact (trivToE_mfderiv_eq_fderiv (h.regular.mdifferentiable (by decide) _)
      (chartLeviCivitaGoodSet_mem_chartAt_source hx) v).symm
  have hc : ContDiffAt ℝ ∞ c p :=
    ((contMDiffAt_extChartAt' (I := I₁) (mem_chart_source E (Φ p))).comp
      p (h.regular p)).contDiffAt
  obtain ⟨L,hl,heq⟩ := he p (mem_of_mem_nhds ho)
  have hv : Surjective (vert (fderiv ℝ c p)) := by
    rw [heq]
    exact hl.2.comp (h.vertical z)
  have hi : Injective (fun v : ℂ => fderiv ℝ c p (v,0)) := by
    rw [heq]
    exact hl.1.comp (h.immersed z)
  have hc' : ContDiffAt ℝ ∞ (fderiv ℝ c) p := hc.fderiv_right (by simp)
  have hd : ContinuousAt (fun t : Space F × ℝ => fderiv ℝ c t.1) (p,0) :=
    ContinuousAt.comp (f := Prod.fst) (x := (p,(0:ℝ))) hc'.continuousAt continuousAt_fst
  have hg : ContinuousAt (fun t : Space F × ℝ => vert (fderiv ℝ c t.1)) (p,0) :=
    hd.clm_comp continuousAt_const
  filter_upwards [continuousAt_fst.preimage_mem_nhds ho,
      hg.eventually (surjective_near hv),
      (hd.prodMk continuousAt_snd).eventually (injective_small hi)] with t ht hu hw
  obtain ⟨R,hr,heR⟩ := he t.1 ht
  apply RegularAtScale.of_comp (L := R) _ hr.1
  rw [← heR]
  exact ⟨hu,hw⟩

end AncientKRF.Sphere.Dolbeault
end
