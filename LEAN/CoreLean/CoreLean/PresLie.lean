module

public import CoreLean.SRLarge
public import CoreLean.JacZ
public import CoreLean.PresLieBase

@[expose] public section

/-!
# Operators of data: the maps which send `𝔤^c`-valued data to `𝔤^c`-valued data

The data of the core take their values in `𝔤^c` (the core's definition of data), and its operators of data map data
to data. Here the data are all the functions of the bonds with values in the matrices, and `PresLie G T` says that
`T` maps the `𝔤^c`-valued ones to `𝔤^c`-valued ones. This class contains the identity and the restrictions, and is
closed under sums, scalar multiples, composition, products along lists (`presLie_foldr`) (`PresLieBase`), and
here: the restrictions (`presLie_restrBonds`) and integrals over a parameter (`presLie_integral`, `𝔤^c` being a closed
subspace, the image of a continuous projection).
-/

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal JacReal JacZ

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

local notation "E" => (LBond S → Mat)

variable [NeZero N] in
/-- The restriction to a set of bonds is an operator of data. -/
lemma presLie_restrBonds (Sset : Set (LBond S)) : PresLie G (restrBonds (N := N) Sset) := fun _ hf c =>
  restrBonds_mem_lieC Sset hf c

/-- An integral of matrices of `𝔤^c` lies in `𝔤^c`. -/
lemma integral_mem_lieC (hG : G.LieInput) {μ : Measure ℝ} {g : ℝ → Mat} (hg : Integrable g μ)
    (hmem : ∀ᵐ x ∂μ, g x ∈ G.lieC) : ∫ x, g x ∂μ ∈ G.lieC := by
  set Q : Mat →L[ℂ] Mat := (VC hG).subtypeL.comp (projC hG)
  have hQ : ∀ X ∈ G.lieC, Q X = X := fun X hX => by
    show ((projC hG X : VC hG) : Mat) = X
    have := projC_mem hG ⟨X, (GaugeGroup.mem_lieCSubmodule hG).2 hX⟩
    rw [this]
  have h1 : ∫ x, g x ∂μ = ∫ x, Q (g x) ∂μ :=
    integral_congr_ae (hmem.mono fun x hx => (hQ _ hx).symm)
  rw [h1, Q.integral_comp_comm hg]
  exact (GaugeGroup.mem_lieCSubmodule hG).1 (projC hG _).2

/-- **An integral of operators of data is an operator of data.** -/
lemma presLie_integral (hG : G.LieInput) {a : ℝ} {K : ℝ → E →L[ℂ] E} (hK : ∀ x ∈ Ioc (0 : ℝ) a, PresLie G (K x))
    (hint : IntegrableOn K (Ioc 0 a)) : PresLie G (∫ x in Ioc 0 a, K x) := fun f hf c => by
  have e : (∫ x in Ioc 0 a, K x) f c = ∫ x in Ioc 0 a, K x f c := by
    rw [ContinuousLinearMap.integral_apply hint]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c).integral_comp_comm
      ((ContinuousLinearMap.apply ℂ E f).integrable_comp hint) |>.symm
  rw [e]
  have hi : Integrable (fun x => K x f c) (volume.restrict (Ioc 0 a)) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c).integrable_comp
      ((ContinuousLinearMap.apply ℂ E f).integrable_comp hint)
  exact integral_mem_lieC hG hi ((ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun x hx => hK x hx f hf c))

end WalkFamilies

end CoreLean
