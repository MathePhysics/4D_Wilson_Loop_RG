module

public import CoreLean.LAKCube7
public import CoreLean.LAKCube8

@[expose] public section

/-! # `𝖪_{□'} = 𝖪_□` for corresponding cubes, given the numbers `𝖼^Z` of corresponding boxes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the map of the terms is a bijection of the contributing terms of
`𝖪_□` onto those of `𝖪_{□'}` (`KCond_termMap`, `termMap_injOn`, `termMap_surj`), with the same weights
(`termWeight_termMap`); so the two sums agree once the numbers `𝖼^{Z_τ}_τ` and `𝖼^{Z_{τ'}}_{τ'}` of corresponding terms
agree (`KCube_grid`).
* `KCube_grid`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {Gg : GaugeGroup N}

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
  {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
  (hk : IsGood G.S G.n k) (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
  (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
  (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hNt in
/-- **`𝖪_{□'} = 𝖪_□` for a cube `□ ∈ 𝒢_{n+1}` with `□̂₀ ⊂ Y` and its image, given the numbers `𝖼^Z` of corresponding
contributing terms** (see the module documentation). -/
theorem KCube_grid {hG : Gg.LieInput} (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S') {β β' : ℕ → ℝ} (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 G.S)) (Θ : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 G.S)) (h' : Form1 N (SequenceAverages.N0 G.S'))
    (Θ' : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ) (H' : Form1 N (SequenceAverages.N0 G.S'))
    (hbox : ∀ τ (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ)
      (hτ' : KCond OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ (G.termMap τ)),
      boxInt Q' (box G.S' G.n (G.termMap τ)) hτ'.2.2.1 (boxFn E' (G.termMap τ) hτ'.2.2.1 (cZ' _ hτ'.2.2.1)) h'
          (cubeAp G.S' (Fin.last G.n) (imgIdx hmM hvd hdN hdN' k hkX) Θ' H')
          (cubeFieldA G.S' Θ' (zetaSite (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩)) H') =
        boxInt Q (box G.S G.n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h
          (cubeAp G.S (Fin.last G.n) k Θ H) (cubeFieldA G.S Θ (zetaSite (some ⟨Fin.last G.n, ⟨k, hk⟩⟩)) H)) :
    KCube Q' OD' E' β' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ cZ' h' Θ' H' =
      KCube Q OD E β (Fin.last G.n) ⟨k, hk⟩ cZ h Θ H := by
  refine KCube_transport Q Q' OD OD' E E' β β' (Fin.last G.n) ⟨k, hk⟩ ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ cZ cZ' h Θ H
    h' Θ' H' G.termMap
    (fun τ hτ => (KCond_termMap hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ).1)
    (fun τ₁ τ₂ h₁ h₂ e => termMap_injOn hmM hvd hdN hdN' h10 h10' hab hab' hR k hk hsub OD OD' hNt h₁ h₂ e)
    (fun τ' hτ' => termMap_surj hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ')
    fun τ hτ => ?_
  have hτ' := (KCond_termMap hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ).1
  rw [cubeTermSummand_of Q OD E β _ _ cZ h Θ H hτ, cubeTermSummand_of Q' OD' E' β' _ _ cZ' h' Θ' H' hτ',
    termWeight_termMap G hβ, hbox τ hτ hτ']

end WGrid
end GridMaps
end CoreLean
