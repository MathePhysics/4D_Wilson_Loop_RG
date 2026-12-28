module

public import CoreLean.SA1f
public import CoreLean.P3B8

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA6a: a plaquette of `□̃⁹`, and the signs of the numbers

`□̃⁹` contains the plaquette `p_{01}` at the reduction of the centre of `□` (`projZ_mem_tcube`). So if `□̃⁹ ⊂ Y^♯`, the
hypotheses of the lemma at that plaquette give `t ≥ 0` (`eq:argument-regular`), `n' ≥ 0` (the bound of `A'`), and
`γ₀ ≥ 0` (`LocalSizeAt`).
* `projZ_add_single`, `enl9_plaq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma projZ_add_single (S : SeqDom) (Y : Fin 4 → ℤ) (μ : Fin 4) :
    projZ S (Y + Pi.single μ 1) = projZ S Y + unit _ μ := by
  funext ν
  simp only [projZ, Pi.add_apply]
  by_cases h : ν = μ
  · subst h; simp [unit]
  · simp [unit, Pi.single_apply, h]

theorem enl9_plaq {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hnk : n < S.k) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) :
    ∃ x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)), x ∈ enl q 9 ∧ x + unit _ 0 ∈ enl q 9 ∧ x + unit _ 1 ∈ enl q 9 ∧
      x + unit _ 0 + unit _ 1 ∈ enl q 9 := by
  have hj : (q.1 : ℕ) ≤ n := scale_le_of_InD hD hq
  obtain ⟨-, hT⟩ := box_sizes (L := S.L) (mM := S.mM) (mT := S.mT) (k := S.k) (mw := mw) (m := 9) (RW := RW)
    S.Lpos hj hnk (by omega) hsz S.mM_le
  have hT' : (9 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) + 1 ≤
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) := hT
  set c := cubeCI hM hR q
  have hP : (1 : ℤ) ≤ ((walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  have hbox : ∀ Y : Fin 4 → ℤ, (∀ ν, c ν ≤ Y ν ∧ Y ν ≤ c ν + 1) →
      projZ (walkSeq S n mw hmw hC) Y ∈ enl q 9 := fun Y hY =>
    projZ_mem_tcube hT' fun ν => by
      obtain ⟨h1, h2⟩ := hY ν
      simp only [cubeLo, cubeHi]
      push_cast at hP ⊢
      constructor <;> nlinarith
  have hs : ∀ δ : Fin 4 → ℤ, (∀ ν, 0 ≤ δ ν ∧ δ ν ≤ 1) → ∀ ν, c ν ≤ (c + δ) ν ∧ (c + δ) ν ≤ c ν + 1 :=
    fun δ hδ ν => by simp only [Pi.add_apply]; constructor <;> linarith [(hδ ν).1, (hδ ν).2]
  have hsingle : ∀ (μ ν : Fin 4), 0 ≤ (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) ν ∧
      (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) ν ≤ 1 := fun μ ν => by
    by_cases h : ν = μ
    · subst h; simp
    · simp [Pi.single_apply, h]
  refine ⟨projZ (walkSeq S n mw hmw hC) c, ?_, ?_, ?_, ?_⟩
  · exact hbox c fun ν => ⟨le_rfl, by linarith⟩
  · rw [← projZ_add_single]
    exact hbox _ (hs _ (hsingle 0))
  · rw [← projZ_add_single]
    exact hbox _ (hs _ (hsingle 1))
  · rw [← projZ_add_single, ← projZ_add_single]
    refine hbox _ fun ν => ?_
    have h0 := hsingle 0 ν
    have h1 := hsingle 1 ν
    have h01 : (Pi.single (0 : Fin 4) (1 : ℤ) : Fin 4 → ℤ) ν + (Pi.single (1 : Fin 4) (1 : ℤ) : Fin 4 → ℤ) ν ≤ 1 := by
      fin_cases ν <;> simp
    simp only [Pi.add_apply]
    constructor <;> linarith

end WalkFamilies
end CoreLean

end
