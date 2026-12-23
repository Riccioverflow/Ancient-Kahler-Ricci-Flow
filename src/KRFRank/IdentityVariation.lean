import KRFRank.VariationUnique

/-! # Velocities of smooth families of holomorphic maps through the identity -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Analysis.ODE

namespace AncientKRF.Sphere.Dolbeault
open TwoPlanes
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
  {X : SmoothField I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "TM" => TangentBundle I M

open DifferentialGeometry.Geometry.Comparison.Variation
variable {f : ℝ → M → M}

structure IdentityPath (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (f : ℝ → M → M) : Prop where
  regular : ContMDiff (ModelWithCorners.prod Iᵣ I) I ∞ (uncurry f)
  initial : f 0 = id

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem IdentityPath.velocity_smooth (h : IdentityPath I f) :
    ContMDiff I I.tangent ∞ (fun x : M =>
      (⟨x,(mfderiv Iᵣ I (fun t => f t x) 0 (1 : ℝ) : E)⟩ : TM)) := by
  have hf : ContMDiff (I.prod Iᵣ) I ∞ (uncurry (fun x t => f t x)) :=
    h.regular.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hv := ContMDiff.tangentMap_const_apply (f := fun x t => f t x) (m := ∞)
    hf 0 (1 : ℝ) (by simp)
  refine hv.congr fun x => ?_
  exact congrArg (fun y : M => (⟨y,(mfderiv Iᵣ I (fun t => f t x) 0 (1 : ℝ) : E)⟩ : TM))
    (congrFun h.initial x).symm

def IdentityPath.velocity (h : IdentityPath I f) : SmoothField I M :=
  ⟨fun x => (mfderiv Iᵣ I (fun t => f t x) 0 (1 : ℝ) : E),h.velocity_smooth⟩

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem IdentityPath.slice (h : IdentityPath I f) (s : ℝ) : ContMDiff I I ∞ (f s) :=
  h.regular.comp (contMDiff_const.prodMk contMDiff_id)

omit [CompleteSpace E] in
theorem IdentityPath.mixed [BoundarylessManifold I M] (h : IdentityPath I f)
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    (covDerivAlong g (fun s => f s x) (fun s => mfderiv I I (f s) x v) 0 : E) =
    leviCivitaConnection g h.velocity x v := by
  obtain ⟨c,hc,_,hx,hv⟩ := Curve.exists_smooth_curve (I := I) x v univ isOpen_univ (mem_univ x)
  subst x
  let U := fun r s => f s (c r)
  have hu : ContMDiff (ModelWithCorners.prod Iᵣ Iᵣ) I ∞ (uncurry U) :=
    h.regular.comp (contMDiff_snd.prodMk (hc.comp contMDiff_fst))
  have hm : Coordinates.IsSmoothVariation (I := I) U :=
    hu.of_le (WithTop.coe_le_coe.mpr (le_top : (8 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hs (s : ℝ) : (mfderiv Iᵣ I (fun u => U u s) 0 (1 : ℝ) : E) =
      mfderiv I I (f s) (c 0) v := by
    change mfderiv Iᵣ I (f s ∘ c) 0 (1 : ℝ) = _
    rw [mfderiv_comp_apply 0 ((h.slice s).mdifferentiableAt (by decide))
      (hc.mdifferentiableAt (by decide)),hv]
  have he := FirstVariation.commute_ds_dt_intrinsic g U hm 0
  have ht : (fun s => (mfderiv Iᵣ I (fun u => U u s) 0 (1 : ℝ) : E)) =
      fun s => (mfderiv I I (f s) (c 0) v : E) := funext hs
  have hi : (fun r => U r 0) = c := funext fun r => congrFun h.initial (c r)
  have hV : (fun r => (mfderiv Iᵣ I (fun u => U r u) 0 (1 : ℝ) : E)) =
      fun r => (h.velocity (c r) : E) := rfl
  rw [ht,hV,hi,Covariant.covDerivAlong_restrict_eq_leviCivita g c h.velocity 0 hc
    (h.velocity.contMDiff.mdifferentiableAt (by decide)),hv] at he
  exact he.symm

omit [CompleteSpace E] in
theorem IdentityPath.holomorphic [BoundarylessManifold I M] (h : IdentityPath I f)
    (hk : IsKahler g J)
    (hj : ∀ t x v, mfderiv I I (f t) x (J x v) = J (f t x) (mfderiv I I (f t) x v)) :
    HolField g J h.velocity := by
  intro x v
  have hd : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨f t x,mfderiv I I (f t) x v⟩ : TM)) :=
    ContMDiff.tangentMap_const_apply h.regular (f := f) x v (by simp)
  have he := (Cover.rotate_along hk (c := fun s => f s x)
    (fun t => mfderiv I I (f t) x v) 0 (hd 0)).2
  have hr : (fun s => J (f s x) (mfderiv I I (f s) x v)) =
      (fun s => mfderiv I I (f s) x (J x v)) := funext fun s => (hj s x v).symm
  rw [hr] at he
  let L : M → E →ₗ[ℝ] E := fun x => J x
  refine (h.mixed g x (J x v)).symm.trans (he.trans ?_)
  change L (f 0 x) (covDerivAlong g (fun s => f s x) (fun s => mfderiv I I (f s) x v) 0 : E) =
    L x (leviCivitaConnection g h.velocity x v)
  rw [h.mixed g x v,congrFun h.initial x]
  rfl


end AncientKRF.Sphere.Dolbeault
end
