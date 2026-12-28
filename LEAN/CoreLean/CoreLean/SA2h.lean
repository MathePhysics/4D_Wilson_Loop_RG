module

public import CoreLean.LB1
public import CoreLean.USE0

@[expose] public section

/-! # `lem:space-admissible`, SA2h: admissibility from the smallness and the size of the second entry

* `qSmall_mono`: `𝔔`-smallness with `α + α₁ < c` is monotone in `c`.
* `admissible_of_parts`: a quadruple small on `□̃^{r+9}` with `α + α₁ < c'_Γ` for every cube of `𝒟` and `r ≤ R_W` with
  `□̃^{r+9} ⊂ Y`, and with the size of its second entry less than `γ` on every `□̃⁹ ⊂ Y`, is admissible on `Y` for
  `𝔔_{ΓX}` and for `𝔔_X` (the last sentence of the step "The complex part", and "with the last step in
  `𝔔_{ΓX}(□, r)`" of the step "The second entry").
* `DivergenceFormsOn` read at a place: `div_K_le`, `div_K_holder_le`, `div_ψ_le`, `div_ψ_holder_le`, `div_p_le`, and the
  bound of the complex part at a bond, `formValue_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational Transports AverageHolo Set

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma qSmall_mono (G : GaugeGroup N) {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {c c' : ℝ}
    (h : c ≤ c') (m : ℕ) (q : Cube T hM hR) : QSmall (N := N) G c m q ⊆ QSmall G c' m q := by
  rintro Φ ⟨α, α₁, h0, h1, hc, hs⟩
  exact ⟨α, α₁, h0, h1, hc.trans_le h, hs⟩

/-- **Admissibility for `𝔔_{ΓX}` and `𝔔_X` from the smallness and the size of the second entry.** -/
theorem admissible_of_parts [NeZero N] (G : GaugeGroup N) {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM}
    {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) (RW n RX : ℕ)
    {ccube cE cGam cGam' γ β : ℝ} (h1 : cGam' ≤ cGam) (h2 : cGam ≤ cE) (h3 : cE ≤ ccube)
    (Y : Set (Site (SequenceAverages.N0 T))) (Φ : Quad T N)
    (hsm : ∀ q r, (toDomainsDirichlet T hM hR hD).InD q → r ≤ RW → enl q (r + 9) ⊆ Y → Φ ∈ QSmall G cGam' (r + 9) q)
    (hvx : ∀ q, (toDomainsDirichlet T hM hR hD).InD q → enl q 9 ⊆ Y → vxSize q β Φ < γ) :
    Admissible hD RW (QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β) Y Φ ∧
      Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Y Φ := by
  have hv : ∀ q r, (toDomainsDirichlet T hM hR hD).InD q → r ≤ RW → enl q (r + 9) ⊆ Y →
      Φ ∈ QvT (hM := hM) (hR := hR) G ccube γ β q r := by
    intro q r hq hr hY
    unfold QvT
    split_ifs with h0
    · subst h0
      exact ⟨qSmall_mono G (h1.trans (h2.trans h3)) _ _ (hsm q 0 hq hr hY), hvx q hq hY⟩
    · trivial
  have hy : ∀ q r, (toDomainsDirichlet T hM hR hD).InD q → r ≤ RW → enl q (r + 9) ⊆ Y →
      Φ ∈ QY (hM := hM) (hR := hR) G ccube cE RX q r := by
    intro q r hq hr hY
    have hs := hsm q r hq hr hY
    unfold QY
    split_ifs with h0 h0'
    · subst h0
      exact ⟨qSmall_mono G (h1.trans (h2.trans h3)) _ _ hs, qSmall_mono G (h1.trans h2) _ _ hs⟩
    · subst h0'
      exact qSmall_mono G (h1.trans h2) _ _ hs
    · trivial
  refine ⟨fun q r hq hr hY => ⟨?_, hv q r hq hr hY⟩, fun q r hq hr hY => ⟨hy q r hq hr hY, hv q r hq hr hY⟩⟩
  have hs := hsm q r hq hr hY
  unfold QGam'
  split_ifs with hrn
  · rw [← hrn.1]; exact hs
  · unfold QGam
    split_ifs with h0
    · subst h0
      exact ⟨hy q 0 hq hr hY, qSmall_mono G h1 _ _ hs⟩
    · exact hy q r hq hr hY

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {βd : ℝ} {Z : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {γ₀ : ℝ} {J : Form1 N (SequenceAverages.N0 S)}
  {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}

lemma div_K_le (h : DivergenceFormsOn S hG βd Z U j γ₀ J K ψ p) {μ ν : Fin 4} (hμν : μ ≠ ν)
    {x : Site (SequenceAverages.N0 S)} (hx : PlaqIn (fineSet S Z) μ ν x) :
    sp S.L S.k j ^ 2 * ‖K μ ν x‖ ≤ γ₀ :=
  le_trans (mul_le_mul_of_nonneg_left
    (le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => q.1 ≠ q.2.1 ∧
      PlaqIn (fineSet S Z) q.1 q.2.1 q.2.2) (f := fun q => ‖K q.1 q.2.1 q.2.2‖) (a := (μ, ν, x)) ⟨hμν, hx⟩)
    (sq_nonneg _)) h.K_sup

lemma div_ψ_le (h : DivergenceFormsOn S hG βd Z U j γ₀ J K ψ p) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ fineSet S Z) : sp S.L S.k j ^ 2 * ‖ψ x‖ ≤ γ₀ :=
  le_trans (mul_le_mul_of_nonneg_left
    (le_supOn (P := fun x : Site (SequenceAverages.N0 S) => x ∈ fineSet S Z) (f := fun x => ‖ψ x‖) hx)
    (sq_nonneg _)) h.ψ_sup

lemma div_p_le (h : DivergenceFormsOn S hG βd Z U j γ₀ J K ψ p) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : IsInteriorBond S (fineSet S Z) μ x) : sp S.L S.k j ^ 3 * ‖p μ x‖ ≤ γ₀ :=
  le_trans (mul_le_mul_of_nonneg_left
    (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => IsInteriorBond S (fineSet S Z) q.1 q.2)
      (f := fun q => ‖p q.1 q.2‖) (a := (μ, x)) hx)
    (by have : 0 ≤ sp S.L S.k j := by simp only [sp]; have := eta_pos (k := S.k) S.Lpos; positivity
        positivity)) h.p_sup

lemma div_K_holder_le (h : DivergenceFormsOn S hG βd Z U j γ₀ J K ψ p) {μ ν : Fin 4} (hμν : μ ≠ ν)
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))}
    (hb : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty _ _) x x' ⊆ Z) (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ S.L ^ j) (hγ : IsShortest x x' γ) :
    sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-βd) * ‖Ad (U.hol γ) (K μ ν x') - K μ ν x‖) ≤
      γ₀ := by
  have hle := (holderNormOn_le_iff (L := S.L) (j := j) (U := U) (β := βd)
    (f := fun q : Fin 4 × Fin 4 => K q.1 q.2)
    (P := fun q x x' => q.1 ≠ q.2 ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Z)
    holderNormOn_nonneg).1 le_rfl (μ, ν) x x' γ ⟨hμν, hb⟩ hne hd hγ
  exact le_trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _)) h.K_holder

lemma div_ψ_holder_le (h : DivergenceFormsOn S hG βd Z U j γ₀ J K ψ p)
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))}
    (hb : pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ Z) (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ S.L ^ j) (hγ : IsShortest x x' γ) :
    sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-βd) * ‖Ad (U.hol γ) (ψ x') - ψ x‖) ≤ γ₀ := by
  have hle := (holderNormOn_le_iff (L := S.L) (j := j) (U := U) (β := βd) (f := fun _ : Unit => ψ)
    (P := fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ Z)
    holderNormOn_nonneg).1 le_rfl () x x' γ hb hne hd hγ
  exact le_trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _)) h.ψ_holder

/-- The complex part at a bond of `Z`. -/
lemma formValue_le {A' : XBonds S Z → Mat} {α₁ : ℝ} (hsup : sp S.L S.k j * sup1On S Z (formValue S Z A') ≤ α₁)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ fineSet S Z) (hx' : x + unit _ μ ∈ fineSet S Z) :
    sp S.L S.k j * ‖formValue S Z A' μ x‖ ≤ α₁ :=
  le_trans (mul_le_mul_of_nonneg_left
    (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S Z) q.1)
      (f := fun q => ‖formValue S Z A' q.1 q.2‖) (a := (μ, x)) ⟨hx, hx'⟩)
    (by simp only [sp]; have := eta_pos (k := S.k) S.Lpos; positivity)) hsup

end WalkFamilies
end CoreLean

end
