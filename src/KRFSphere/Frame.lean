import KRFSphere.EquationConvergence
import KRFComplex.Diagonal
import DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.OpenImmersion
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Locality

/-! # Changing the frame of a pulled-back complex structure -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus.MapConvergence

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,D)

variable {A : D → M} {x : D} {a : M}

def readJ (A : D → M) (J : TangentJ I₁ M) (x : D) : D →L[ℝ] D :=
  let L := mfderiv I₂ I₁ A x
  L.inverse.comp ((J (A x)).toContinuousLinearMap.comp L)

def frames (b : D → E) (x : D) : (D →L[ℝ] E) × (E →L[ℝ] D) :=
  (fderiv ℝ b x,(fderiv ℝ b x).inverse)

def rotateFrame (t : ((D →L[ℝ] E) × (E →L[ℝ] D)) × (E →L[ℝ] E)) : D →L[ℝ] D :=
  t.1.2.comp (t.2.comp t.1.1)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem rotateFrame_smooth : ContDiff ℝ ∞ (rotateFrame (E := E) (D := D)) :=
  contDiff_fst.snd.clm_comp (contDiff_snd.clm_comp contDiff_fst.fst)

omit [FiniteDimensional ℝ D] [IsManifold I₁ ∞ M] in
theorem readJ_apply (h : IsLocalDiffeomorphAt I₂ I₁ ∞ A x) (J : TangentJ I₁ M) (v : D) :
    mfderiv I₂ I₁ A x (readJ A J x v) = J (A x) (mfderiv I₂ I₁ A x v) := by
  let L := h.mfderivToContinuousLinearEquiv (by decide)
  change L ((L : TangentSpace I₂ x →L[ℝ] TangentSpace I₁ (A x)).inverse
    (J (A x) (L v))) = J (A x) (L v)
  rw [ContinuousLinearMap.inverse_equiv]
  exact L.apply_symm_apply _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem frame_inv (h : IsLocalDiffeomorphAt I₂ I₁ ∞ A x)
    (ha : A x ∈ (extChartAt I₁ a).source) :
    (fderiv ℝ (extChartAt I₁ a ∘ A) x).IsInvertible := by
  have hx : A x ∈ chartLeviCivitaGoodSet (I := I₁) a := by
    rwa [chartLeviCivitaGoodSet_eq_extChartAt_source]
  have hc : (trivToE I₁ a (A x)).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := trivFromE I₁ a (A x))
    · exact ContinuousLinearMap.ext (Parallel.to_from hx)
    exact ContinuousLinearMap.ext (Parallel.from_to hx)
  let L := h.mfderivToContinuousLinearEquiv (by decide)
  have hd : (mfderiv I₂ I₁ A x).IsInvertible := ⟨L,rfl⟩
  have he : fderiv ℝ (extChartAt I₁ a ∘ A) x =
      (trivToE I₁ a (A x)).comp (mfderiv I₂ I₁ A x) :=
    ContinuousLinearMap.ext (fun v =>
      (trivToE_mfderiv_eq_fderiv (h.contMDiffAt.mdifferentiableAt (by decide))
        (chartLeviCivitaGoodSet_mem_chartAt_source hx) v).symm)
  rw [he]
  exact hc.comp hd

omit [FiniteDimensional ℝ D] in
theorem readJ_frame (h : IsLocalDiffeomorphAt I₂ I₁ ∞ A x)
    (ha : A x ∈ (extChartAt I₁ a).source) (J : TangentJ I₁ M) :
    readJ A J x = rotateFrame (frames (extChartAt I₁ a ∘ A) x,
      Parallel.matrix J a (extChartAt I₁ a (A x))) := by
  have hx : A x ∈ chartLeviCivitaGoodSet (I := I₁) a := by
    rwa [chartLeviCivitaGoodSet_eq_extChartAt_source]
  have he := trivToE_mfderiv_eq_fderiv (h.contMDiffAt.mdifferentiableAt (by decide))
    (chartLeviCivitaGoodSet_mem_chartAt_source hx)
  apply ContinuousLinearMap.ext
  intro v
  symm
  apply (frame_inv h ha).inverse_apply_eq.mpr
  change Parallel.matrix J a (extChartAt I₁ a (A x))
    (fderiv ℝ (extChartAt I₁ a ∘ A) x v) = _
  rw [← he v,Parallel.matrix_vector _ hx,← he,readJ_apply h]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem frame_base (h : IsLocalDiffeomorphAt I₂ I₁ ∞ A x)
    (ha : A x ∈ (extChartAt I₁ a).source) :
    ContDiffAt ℝ ∞ (extChartAt I₁ a ∘ A) x := by
  have hx : A x ∈ chartLeviCivitaGoodSet (I := I₁) a := by
    rwa [chartLeviCivitaGoodSet_eq_extChartAt_source]
  exact ((contMDiffAt_extChartAt' (chartLeviCivitaGoodSet_mem_chartAt_source hx)).comp
    x h.contMDiffAt).contDiffAt

omit [FiniteDimensional ℝ E] in
theorem frames_smooth (h : IsLocalDiffeomorphAt I₂ I₁ ∞ A x)
    (ha : A x ∈ (extChartAt I₁ a).source) :
    ContDiffAt ℝ ∞ (frames (extChartAt I₁ a ∘ A)) x := by
  let : CompleteSpace D := FiniteDimensional.completeSpace ℝ D
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (extChartAt I₁ a ∘ A)) x :=
    (frame_base h ha).fderiv_right (by simp)
  exact hd.prodMk ((frame_inv h ha).contDiffAt_map_inverse.comp x hd)

end AncientKRF.Sphere.Dolbeault
end
