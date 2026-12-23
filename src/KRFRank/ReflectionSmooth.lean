import KRFRank.ReflectionLog

/-! # Extending joint smoothness one logarithm neighborhood at a time -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "TM" => TangentBundle I M
local notation "I₀" => ModelWithCorners.prod I I
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {S : M → M → M} {P : TangentBundle I M → M}

def regularCenters (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (S : M → M → M) (p : M) : Set M :=
  {r | ∀ᶠ q in 𝓝 p, ContMDiffAt (I.prod I) I ∞ (uncurry S) (q,r)}

theorem Reflections.seed (h : Reflections P S) (p : M) : p ∈ regularCenters I S p := by
  obtain ⟨U,L,ho,hp,hl,he⟩ := h.logs p
  have hc : ContinuousAt (fun q : M => (q,p)) p := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds hp)] with q hq
  have hu := contMDiffAt_tangent_smul (a := fun _ : M × M => (-1 : ℝ))
    contMDiffAt_const (hl.contMDiffAt (ho.mem_nhds (show (q,p) ∈ U from hq)))
  refine (h.smooth.contMDiffAt.comp (q,p) hu).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds (show (q,p) ∈ U from hq)] with z hz
  exact (congrArg₂ S (he z hz).1.symm (he z hz).2.symm).trans (h.reverse (L z))

theorem Reflections.extend (h : Reflections P S) {p r y : M}
    (hr : r ∈ regularCenters I S p) {U : Set (M × M)} {L : M × M → TM}
    (ho : IsOpen U) (hy : (r,y) ∈ U) (hl : ContMDiffOn I₀ I.tangent ∞ L U)
    (he : ∀ z ∈ U, (L z).proj = z.1 ∧ P (L z) = z.2) :
    y ∈ regularCenters I S p := by
  change ∀ᶠ q in 𝓝 p, ContMDiffAt I₀ I ∞ (uncurry S) (q,r) at hr
  filter_upwards [eventually_eventually_nhds.mpr hr] with q hq
  let b := fun z : M × M => (r,z.2)
  let f := fun z : M × M => carry z.1 (L (b z))
  have hb : ContMDiff I₀ I₀ ∞ b := contMDiff_const.prodMk contMDiff_snd
  have hl' : ContMDiffAt I₀ I.tangent ∞ (L ∘ b) (q,y) :=
    (hl.contMDiffAt (ho.mem_nhds hy)).comp (q,y) (hb _)
  have hf : ContMDiffAt I₀ (ModelWithCorners.prod I I).tangent ∞ f (q,y) :=
    carry_smooth.contMDiffAt.comp _ (contMDiffAt_fst.prodMk hl')
  have hd : ContMDiffAt I₀ I ∞ (uncurry S) (f (q,y)).proj := by
    change ContMDiffAt I₀ I ∞ (uncurry S) (q,(L (r,y)).proj)
    rw [(he _ hy).1]
    exact hq.self_of_nhds
  have ht := ContMDiffAt.contMDiffAt_tangentMap (X := f (q,y)) (m := ∞) hd (by simp)
  refine (h.smooth.contMDiffAt.comp _ (ht.comp _ hf)).congr_of_eventuallyEq ?_
  have hp : ContinuousAt (@Prod.fst M M) (q,y) := continuousAt_fst
  filter_upwards [(hb.continuous.continuousAt (x := (q,y))).preimage_mem_nhds (ho.mem_nhds hy),
    hp.eventually hq] with z hz hz'
  have hv : MDifferentiableAt I₀ I (uncurry S) (z.1,(L (b z)).proj) := by
    rw [(he (b z) hz).1]
    exact hz'.mdifferentiableAt (by decide)
  exact (congrArg (S z.1) (he (b z) hz).2.symm).trans (h.propagate_eq z.1 (L (b z)) hv)

theorem Reflections.joint [PreconnectedSpace M] (h : Reflections P S) :
    ContMDiff I₀ I ∞ (uncurry S) := by
  rintro ⟨p,y⟩
  let V := regularCenters I S p
  have ho : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨U,L,hu,hx',hl,he⟩ := h.logs x
    have hc : ContinuousAt (fun z : M => (x,z)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.preimage_mem_nhds (hu.mem_nhds hx')] with z hz
    exact h.extend hx hu hz hl he
  have hc : IsOpen Vᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨U,L,hu,hx',hl,he⟩ := h.logs x
    have hd : ContinuousAt (fun z : M => (z,x)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hd.preimage_mem_nhds (hu.mem_nhds hx')] with z hz
    exact fun h' => hx (h.extend h' hu hz hl he)
  have he : V = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨p,h.seed p⟩
  have hy : ∀ᶠ q in 𝓝 p, ContMDiffAt I₀ I ∞ (uncurry S) (q,y) :=
    show y ∈ V by rw [he]; trivial
  exact hy.self_of_nhds


end AncientKRF.Sphere.Dolbeault
end
