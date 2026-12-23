import DifferentialGeometry.Geometry.Metric.SmoothTangentScaling
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Joint regularity of point reflections on the diagonal -/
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

/-- The exponential and local logarithm properties used to propagate joint smoothness. -/
structure Reflections (P : TM → M) (S : M → M → M) : Prop where
  smooth : ContMDiff I.tangent I ∞ P
  logs : ∀ p : M, ∃ (U : Set (M × M)) (L : M × M → TM),
    IsOpen U ∧ (p,p) ∈ U ∧ ContMDiffOn I₀ I.tangent ∞ L U ∧
      ∀ z ∈ U, (L z).proj = z.1 ∧ P (L z) = z.2
  fixed : ∀ x, S x x = x
  negative : ∀ x (v : TangentSpace I x), mfderiv I I (S x) x v = -v
  equivariant : ∀ a x (v : TangentSpace I x),
    S a (P ⟨x,v⟩) = P ⟨S a x,mfderiv I I (S a) x v⟩

theorem Reflections.reverse (h : Reflections P S) (y : TM) :
    S y.proj (P y) = P ⟨y.proj,(-1 : ℝ) • y.2⟩ := by
  obtain ⟨x,v⟩ := y
  change S x (P ⟨x,v⟩) = P ⟨x,(-1 : ℝ) • v⟩
  rw [h.equivariant,h.negative,neg_one_smul]
  exact congrArg (fun a : M => P ⟨a,(-v : E)⟩) (h.fixed x)

theorem Reflections.diagonal (h : Reflections P S) (x : M) :
    ContMDiffAt I₀ I ∞ (uncurry S) (x,x) := by
  obtain ⟨U,L,ho,hx,hl,he⟩ := h.logs x
  have hu := contMDiffAt_tangent_smul (a := fun _ : M × M => (-1 : ℝ))
    contMDiffAt_const (hl.contMDiffAt (ho.mem_nhds hx))
  refine (h.smooth.contMDiffAt.comp (x,x) hu).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hx] with z hz
  exact (congrArg₂ S (he z hz).1.symm (he z hz).2.symm).trans (h.reverse (L z))

def carry (q : M) (b : TM) : TangentBundle I₀ (M × M) :=
  (equivTangentBundleProd I M I M).symm (⟨q,0⟩,b)

theorem carry_smooth : ContMDiff (I.prod I.tangent) (ModelWithCorners.prod I I).tangent ∞
    (fun z : M × TM => carry z.1 z.2) :=
  contMDiff_equivTangentBundleProd_symm.comp
    (((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst).prodMk contMDiff_snd)

theorem Reflections.propagate_eq (h : Reflections P S) (q : M) (y : TM)
    (hd : MDifferentiableAt I₀ I (uncurry S) (q,y.proj)) :
    S q (P y) = P (tangentMap I₀ I (uncurry S) (carry q y)) := by
  obtain ⟨x,v⟩ := y
  have hi : MDifferentiable I I₀ (fun z : M => (q,id z)) :=
    mdifferentiable_const.prodMk mdifferentiable_id
  have he := mfderiv_comp_apply (f := fun z : M => (q,id z)) x hd (hi x) v
  rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
    mfderiv_const,mfderiv_id] at he
  exact (h.equivariant q x v).trans (congrArg (fun w => P ⟨S q x,w⟩) he)


end AncientKRF.Sphere.Dolbeault
end
