import KRFSphere.GraphSphere
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # The nonlinear coefficient as a fixed smooth evaluation -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex
variable {p : ℂ →L[ℝ] F} {K : Operator F} {J : StructureMap F}

open DifferentialGeometry.Analysis.Calculus.MapConvergence

/-- The uniform tube used for the normal equations. -/
def tube (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] : Set (Space F) :=
  univ ×ˢ ball 0 2

def jetTube (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] : Set (ℂ × Jet F) :=
  univ ×ˢ ball 0 2

def base (a : ℂ × Jet F) : Space F := (a.1,a.2.1)

def derivPart (a : ℂ × Jet F) : ℂ →L[ℝ] F := a.2.2

def evaluate (b : (ℂ →L[ℝ] F) × Operator F) : F :=
  (1/4:ℝ) • (I • anti (residual (b.2-standard) b.1))

theorem open_tube : IsOpen (tube F) := isOpen_univ.prod isOpen_ball

theorem open_jetTube : IsOpen (jetTube F) := isOpen_univ.prod isOpen_ball

theorem maps_base : MapsTo base (jetTube F) (tube F) := by
  intro a ha
  exact ⟨mem_univ _,mem_ball_zero_iff.mpr
    ((norm_fst_le a.2).trans_lt (mem_ball_zero_iff.mp ha.2))⟩

theorem base_smooth : ContDiff ℝ ∞ (base (F := F)) := by unfold base; fun_prop
theorem part_smooth : ContDiff ℝ ∞ (derivPart (F := F)) := by unfold derivPart; fun_prop

theorem smooth_evaluate : ContDiff ℝ ∞ (evaluate (F := F)) := by
  have hv (c : ℂ) : ContDiff ℝ ∞ (fun b : (ℂ →L[ℝ] F) × Operator F =>
      residual (b.2-standard) b.1 c) := by
    have h₁ : ContDiff ℝ ∞ (fun b : (ℂ →L[ℝ] F) × Operator F => (c,b.1 c)) :=
      contDiff_const.prodMk (contDiff_fst.clm_apply contDiff_const)
    have h₂ : ContDiff ℝ ∞ (fun b : (ℂ →L[ℝ] F) × Operator F =>
        (b.2-standard : Operator F) (c,b.1 c)) :=
      (contDiff_snd.sub contDiff_const).clm_apply h₁
    exact h₂.snd.sub (contDiff_fst.clm_apply h₂.fst)
  exact ((hv 1).add ((hv I).const_smul I)).const_smul I |>.const_smul (1/4:ℝ)

theorem equation_zero : equation (fun _ => (standard : Operator F)) = (fun _ => 0) := by
  funext a
  simp [equation,anti,residual_apply]

theorem equation_smooth (h : ContDiffOn ℝ ∞ J (tube F)) :
    ContDiffOn ℝ ∞ (equation J) (jetTube F) := by
  have ha : ContDiffOn ℝ ∞ (J ∘ base) (jetTube F) :=
    h.comp base_smooth.contDiffOn maps_base
  have hh : ContDiffOn ℝ ∞ (fun a : ℂ × Jet F => (derivPart a,J (base a))) (jetTube F) :=
    (part_smooth (F := F)).contDiffOn.prodMk ha
  change ContDiffOn ℝ ∞ (evaluate ∘ (fun a : ℂ × Jet F => (derivPart a,J (base a)))) (jetTube F)
  exact (smooth_evaluate (F := F)).comp_contDiffOn hh

end AncientKRF.Sphere.Dolbeault
end
