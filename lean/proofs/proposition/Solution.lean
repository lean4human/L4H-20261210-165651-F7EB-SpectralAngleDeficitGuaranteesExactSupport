-- trureturing-ref: 2fb1fc2d4fe229fabbb35f319b1498ba83014907
import Target
import D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles
import Mathlib.Tactic

open D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles

private def sixExtra : Finset (Fin 6 × Fin 6) := {(3, 0), (4, 0)}

private theorem sixExtraDisjoint :
    ∀ edge ∈ sixExtra, ¬ SpectralAngleDeficits.cycleArc edge.1 edge.2 := by
  intro edge he
  have he' : edge = (3, 0) ∨ edge = (4, 0) := by
    simpa only [sixExtra, Finset.mem_insert, Finset.mem_singleton] using he
  rcases he' with rfl | rfl <;> unfold SpectralAngleDeficits.cycleArc <;> decide

private theorem sixArcEquivalence (src dst : Fin 6) :
    SpectralAngleDeficits.arc sixExtra src dst ↔ AllowedArc ({3, 4} : Finset (Fin 6)) src dst := by
  simp only [SpectralAngleDeficits.arc, SpectralAngleDeficits.cycleArc, sixExtra, AllowedArc,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

private theorem sixSatisfiesBoth :
    SpectralAngleDeficits.gcdCondition 5 sixExtra ∧
      SpectralAngleDeficits.countCondition 5 sixExtra := by
  obtain ⟨_, _, _, hBefore, hFour, hThreshold⟩ := six_cycle_support_contrast
  constructor
  · intro d hDiv
    have hOne := hDiv (4, 0) (by decide)
    change d ∣ 1 at hOne
    exact hOne.trans (by decide : 1 ∣ 6)
  · have hCard : (sixExtra.image SpectralAngleDeficits.deficit).card = 2 := by decide
    exact ⟨4, by decide, hFour, hBefore, by simpa only [hCard] using hThreshold⟩

private theorem sixMissingAngle : ¬ SpectralAngleDeficits.fullExactAngles sixExtra := by
  intro hFull
  have hPositive : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hBelowPi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨A, hA, hEig⟩ := hFull (Real.pi / 2) hPositive hBelowPi
  have hSupport : ExactSupport ({3, 4} : Finset (Fin 6)) A := by
    intro dst src
    exact (hA dst src).trans (sixArcEquivalence src dst)
  have hUnit : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.ext_iff]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact six_cycle_support_contrast.2.1 A hSupport 1 one_ne_zero
    (by simpa [hUnit] using hEig)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hNonempty : sixExtra.Nonempty := ⟨(3, 0), by decide⟩
  rcases h with hGcd | hCount
  · exact sixMissingAngle (hGcd 5 sixExtra (by decide) hNonempty sixExtraDisjoint sixSatisfiesBoth.1)
  · exact sixMissingAngle (hCount 5 sixExtra (by decide) hNonempty sixExtraDisjoint sixSatisfiesBoth.2)
