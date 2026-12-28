module

public import CoreLean.ULPE
public import CoreLean.UnitFormLocal
public import CoreLean.LocalUnitsProof

@[expose] public section

/-!
# `lem:unit-localised-positivity`(i)

`unit_localised_positivity_i`: at the walk sequence of the unit lattice, for the family `(Γ_ι)` of
`lem:unit-form-walks`(i) on `𝔔_Γ` (with the long terms `eq:unit-long-terms` and the local positivity
`eq:unit-local-positivity` of `lem:unit-inverse-walks`(i) at `x = 0` as hypotheses on it) and the family `(Γ'_κ)` of
`lem:unit-second-entry`(ii) on `𝔔_{ΓX} ⊂ 𝔔_Γ, 𝔔'_Γ`, under the conditions `eq:localised-positivity-conditions` and
`eq:unit-inverse-conditions`, for a set `Y` containing `□̃^{R_W+9}` for every `□ ∈ 𝒟_n` with `S_□ ≠ ∅`, sets of
indices `J`, `K'` whose walks lie in `Y` with `I^U_□ ⊂ J`, and a quadruple admissible for `𝔔_{ΓX}` on `Y`: the operator
`Γ_{J,K'}` is defined (its series converge) and `Re⟨μ, Γ_{J,K'}μ⟩_h ≥ (3/8)γ_f‖μ‖²` for the functions `μ` on `S` with
values in `𝔤^c` (`eq:localised-positivity`).

The proof is the core's: `eq:ims-localisation` (`ulp_glue`) with `h̄_□(c) = h_□(c₋)` and `Σ_□h̄_□² = 1`
(`hWDir_sum_D`), the bound `(5/8)γ_f` at each cube (`ulp_cube`; the functions `h̄_□` are nonzero on `S` only for cubes
of `𝒟_n`, `index_eq_of_hW`), the double commutators (`ulp_dc`), and the part of the second entry (`ulp_small_part`).
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  BlockFormDirichlet RetainedUnit MultiscaleAverages SequenceOperators CompressedInverse ConcretePairing RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The difference of two partial sums** over `s ⊂ t` is the sum over `t \ s`. -/
lemma tsum_sub_subtype {I E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (f : I → E) {s t : Set I}
    (hst : s ⊆ t) (ht : Summable fun ι : t => f ι.1) :
    (∑' ι : t, f ι.1) - ∑' ι : s, f ι.1 = ∑' ι : (t \ s : Set I), f ι.1 := by
  have ht' : Summable (t.indicator f) := (summable_subtype_iff_indicator).1 ht
  have hs' : Summable (s.indicator f) := by
    have h := ht'.indicator s
    rwa [Set.indicator_indicator, Set.inter_eq_left.2 hst] at h
  rw [tsum_subtype t f, tsum_subtype s f, tsum_subtype (t \ s) f, ← ht'.tsum_sub hs']
  congr 1
  funext ι
  by_cases h1 : ι ∈ t <;> by_cases h2 : ι ∈ s
  · simp [Set.indicator_of_mem h1, h2]
  · simp [h2, h1]
  · exact absurd (hst h2) h1
  · simp [h1, h2]

/-- **The set `S` of bonds of the layer `n`** coming from the bonds `Sb ⊂ 𝖻^*(𝒪)`. -/
def ulpS (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) : Set (LBond (walkSeq S n mw hmw hC)) :=
  {c | ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1}

/-- **The set `S_□`** of the bonds of `S` whose first end lies in `□̃⁰`. -/
def ulpSq (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (q : Cube (walkSeq S n mw hmw hC) hM hR) :
    Set (LBond (walkSeq S n mw hmw hC)) :=
  {c | c ∈ ulpS S mw hmw hC Sb ∧ cm c ∈ enl q 0}


section Main

variable (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
  (hC : RetainedBaseCells (oldSeq S n) mw)

include hn

local notation "WT" => walkSeq S n mw hmw hC

/-- **`lem:unit-localised-positivity`(i)** (see the module documentation). -/
theorem unit_localised_positivity_i (hG : G.LieInput) {hM : 12 ≤ (WT).L ^ (WT).mM} {hR : 12 * (WT).L ≤ (WT).R}
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] (hR3 : 3 ≤ S.R) {RW : ℕ}
    (hsep : 27 * ((20 + 2 * RW) * (WT).L) ≤ (WT).R)
    (𝔔 𝔔' 𝔔X : DomFamily (S := WT) (hM := hM) (hR := hR) (N := N))
    (hX : ∀ q r, 𝔔X q r ⊆ 𝔔 q r) (hX' : ∀ q r, 𝔔X q r ⊆ 𝔔' q r)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad (WT) N → (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat))
    {CU δU : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU) (hK : IsWalkFamily G (dataKind (WT)) (dataKind (WT)) 𝔔 CU 0 δU ω b K)
    (hlong : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ ι, ¬ (ω ι).X ⊆ enl q (RW - 20 * (WT).L) → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ →
        ∀ c ∈ ulpSq S mw hmw hC Sb q, ∀ c' ∈ ulpSq S mw hmw hC Sb q, ∀ Z, ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) *
            Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖)
    {γf : ℝ}
    (hpos : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ Φ, Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      ∀ ν : LBond (WT) → Mat, (∀ c, ν c ∈ G.lieC) → (∀ c, c ∉ ulpSq S mw hmw hC Sb q → ν c = 0) →
        3 / 4 * γf * ∑ c, hs2 (ν c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ ulpSq S mw hmw hC Sb q),
          ntr ((ν c)ᴴ * ((restrBonds (ulpSq S mw hmw hC Sb q)).comp ((((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond (WT) → Mat) +
            ∑' ι : {ι : I | (ω ι).X ⊆ enl q (RW - 20 * (WT).L)}, K ι.1 Φ).comp
              (restrBonds (ulpSq S mw hmw hC Sb q)))) ν c)).re)
    {I' : Type} (ω' : I' → RWalk hD RW) (b' : I' → ℝ)
    (K' : I' → Quad (WT) N → (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat))
    {CIγ δI : ℝ} (hCIγ : 0 ≤ CIγ) (hδI : 0 < δI)
    (hK' : IsWalkFamily G (dataKind (WT)) (dataKind (WT)) 𝔔X CIγ 0 δI ω' b' K')
    (hc1 : 4 * Real.sqrt N * countND RW * CU * ((WT).toContSeq).c1 (1 / 2) (δU / 2) *
      Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) ≤ γf / 8)
    (hc2 : 96 * Real.sqrt N * countND RW ^ 2 * (Cpu (WT).L * ((WT).L : ℝ) ^ 2 * (WT).L) ^ 2 * CU *
      ((WT).toContSeq).c1 (1 / 2) (δU / 2) ≤ γf * δU ^ 2 * (((WT).L : ℝ) ^ (WT).mM) ^ 2)
    (hc3 : 32 * Real.sqrt N * countND RW * CIγ * ((WT).toContSeq).c1 (1 / 2) δI ≤ γf)
    (hr1 : ((WT).toContSeq).r1 (1 / 2) (δU / 2) ≤ (((WT).R * (WT).L ^ (WT).mM : ℕ) : ℝ))
    (hr2 : ((WT).toContSeq).r1 (1 / 2) δI ≤ (((WT).R * (WT).L ^ (WT).mM : ℕ) : ℝ))
    (Y : Set (Site (SequenceAverages.N0 (WT))))
    (hY : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      (ulpSq S mw hmw hC Sb q).Nonempty → enl q (RW + 9) ⊆ Y)
    (J : Set I) (J' : Set I') (hJ : ∀ ι ∈ J, (ω ι).X ⊆ Y) (hJ' : ∀ κ ∈ J', (ω' κ).X ⊆ Y)
    (hIq : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      (ulpSq S mw hmw hC Sb q).Nonempty → ∀ ι, (ω ι).X ⊆ enl q (RW - 20 * (WT).L) → ι ∈ J)
    (Φ : Quad (WT) N) (hΦ : Admissible hD RW 𝔔X Y Φ) :
    Summable (fun ι : J => K ι.1 Φ) ∧ Summable (fun κ : J' => K' κ.1 Φ) ∧
    ∀ μ : LBond (WT) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ ulpS S mw hmw hC Sb → μ c = 0) →
      3 / 8 * γf * ∑ c, hs2 (μ c) ≤
        (∑ c ∈ Finset.univ.filter (· ∈ ulpS S mw hmw hC Sb), ntr ((μ c)ᴴ * ((∑' ι : J, K ι.1 Φ) + ∑' κ : J', K' κ.1 Φ) μ c)).re := by
  set Sset := ulpS S mw hmw hC Sb with hSsetdef
  have hRM : (WT).L ≤ (WT).R * (WT).L ^ (WT).mM := L_le_RM hR
  have hND : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
  set Rf := Finset.univ.filter (· ∈ Sset) with hRf
  -- the bonds of `S`
  have hRn : ∀ c ∈ Sset, c.1.1 = n := fun c hc => by
    rw [hSsetdef] at hc; obtain ⟨b, _, hb⟩ := hc; rw [← hb]
  have hFrom : ∀ c ∈ Sset, FromBO S n c := fun c hc => by
    rw [hSsetdef] at hc; obtain ⟨b, hb, hbc⟩ := hc; exact ⟨b, (hSb hb).1, hbc⟩
  -- the quadruple on the sets of the walks
  have hadmJ : ∀ ι ∈ J, Admissible hD RW 𝔔 (ω ι).X Φ := fun ι hι q r hq hr hsub =>
    hX q r (hΦ q r hq hr (hsub.trans (hJ ι hι)))
  have hadmJ' : ∀ κ ∈ J', Admissible hD RW 𝔔X (ω' κ).X Φ := fun κ hκ => hΦ.mono (hJ' κ hκ)
  have hsJ : Summable fun ι : J => K ι.1 Φ := family_clm_summable_sub hRM hδU.le hK Φ J hadmJ
  have hsJ' : Summable fun κ : J' => K' κ.1 Φ := family_clm_summable_sub hRM hδI.le hK' Φ J' hadmJ'
  refine ⟨hsJ, hsJ', fun μ hμL hμ => ?_⟩
  set A := ∑' ι : J, K ι.1 Φ with hA
  set A' := ∑' κ : J', K' κ.1 Φ with hA'
  -- the entries of the two sums
  have hentA : ∀ c c' Z, ‖entry A c c' Z‖ ≤ countND RW * CU * Real.exp (-(δU * (WT).dF (cm c) (cm c'))) * ‖Z‖ :=
    fun c c' Z => by
      have h := partial_entry_le hsep hδU.le hCU hK J Φ hadmJ c c' Z
      rw [zpow_zero, one_mul] at h
      exact h.trans (le_of_eq (by ring))
  have hentA' : ∀ c c' Z, ‖entry A' c c' Z‖ ≤ countND RW * CIγ * Real.exp (-(δI * (WT).dF (cm c) (cm c'))) * ‖Z‖ :=
    fun c c' Z => by
      have h := partial_entry_le hsep hδI.le hCIγ hK' J' Φ hadmJ' c c' Z
      rw [zpow_zero, one_mul] at h
      exact h.trans (le_of_eq (by ring))
  -- the pairing as a double sum of entries
  have hμR : ∀ c ∉ Rf, μ c = 0 := fun c hc => hμ c (fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  have hpair : ∀ B : (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat), ∑ c ∈ Rf, ntr ((μ c)ᴴ * B μ c) =
      ∑ c ∈ Rf, ∑ c' ∈ Rf, ntr ((μ c)ᴴ * entryL B c c' (μ c')) := fun B => by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [apply_eq_sum_entry_supp B Rf μ hμR c, Matrix.mul_sum, ntr_sum]
    simp only [entryL_apply]
  have hsplit : ∑ c ∈ Rf, ntr ((μ c)ᴴ * (A + A') μ c) =
      ∑ c ∈ Rf, ntr ((μ c)ᴴ * A μ c) + ∑ c ∈ Rf, ntr ((μ c)ᴴ * A' μ c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ContinuousLinearMap.add_apply, Pi.add_apply, Matrix.mul_add, ntr_add']
  -- the bound at each cube
  have hcube : ∀ q ∈ (Finset.univ : Finset {q : Cube (WT) hM hR // (toDomainsDirichlet (WT) hM hR hD).InD q}),
      5 / 8 * γf * ∑ c ∈ Rf, hs2 (((hWDir (WT) hM hR hD q.1 (cm c) : ℝ) : ℂ) • μ c) ≤
        (∑ c ∈ Rf, ∑ c' ∈ Rf, ntr ((((hWDir (WT) hM hR hD q.1 (cm c) : ℝ) : ℂ) • μ c)ᴴ *
          entryL A c c' (((hWDir (WT) hM hR hD q.1 (cm c') : ℝ) : ℂ) • μ c'))).re := by
    intro q _
    set ν : LBond (WT) → Mat := fun c => ((hWDir (WT) hM hR hD q.1 (cm c) : ℝ) : ℂ) • μ c with hνdef
    have hνR : ∀ c ∉ Rf, ν c = 0 := fun c hc => by simp only [hνdef, hμR c hc, smul_zero]
    have hνpair : ∑ c ∈ Rf, ∑ c' ∈ Rf, ntr ((ν c)ᴴ * entryL A c c' (ν c')) = ∑ c ∈ Rf, ntr ((ν c)ᴴ * A ν c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [apply_eq_sum_entry_supp A Rf ν hνR c, Matrix.mul_sum, ntr_sum]
      simp only [entryL_apply]
    show 5 / 8 * γf * ∑ c ∈ Rf, hs2 (ν c) ≤ (∑ c ∈ Rf, ∑ c' ∈ Rf, ntr ((ν c)ᴴ * entryL A c c' (ν c'))).re
    rw [hνpair]
    by_cases hne : ∃ c ∈ Rf, hWDir (WT) hM hR hD q.1 (cm c) ≠ 0 ∧ μ c ≠ 0
    · obtain ⟨c0, hc0, hW0, -⟩ := hne
      have hc0S : c0 ∈ Sset := (Finset.mem_filter.1 hc0).2
      have hqn : (q.1.1 : ℕ) = n := index_eq_of_hW S hn mw hmw hC hD hR3 q.1 q.2 c0 (hFrom c0 hc0S) hW0
      have hmem0 : ∀ c, hWDir (WT) hM hR hD q.1 (cm c) ≠ 0 → cm c ∈ enl q.1 0 := fun c h => by
        by_contra hc; exact h (hWDir_zero_of_not_mem0 hD hc)
      set Sq := ulpSq S mw hmw hC Sb q.1 with hSqdef
      have hne' : Sq.Nonempty := ⟨c0, hc0S, hmem0 c0 hW0⟩
      have hSqS : ∀ c ∈ Sq, c ∈ Sset := fun c hc => hc.1
      have hνSq : ∀ c, c ∉ Sq → ν c = 0 := fun c hc => by
        by_cases hcS : c ∈ Sset
        · have hW : hWDir (WT) hM hR hD q.1 (cm c) = 0 := by
            by_contra hW; exact hc ⟨hcS, hmem0 c hW⟩
          simp only [hνdef, hW, Complex.ofReal_zero, zero_smul]
        · simp only [hνdef, hμ c hcS, smul_zero]
      have hνL : ∀ c, ν c ∈ G.lieC := fun c => (G.lieCSubmodule hG).smul_mem _ (hμL c)
      -- the terms kept and the long terms
      set Iq : Set I := {ι : I | (ω ι).X ⊆ enl q.1 (RW - 20 * (WT).L)} with hIqdef
      have hIqJ : Iq ⊆ J := fun ι hι => hIq q.1 q.2 hqn hne' ι hι
      have hdiff : A - ∑' ι : Iq, K ι.1 Φ = ∑' ι : (J \ Iq : Set I), K ι.1 Φ :=
        tsum_sub_subtype (fun ι => K ι Φ) hIqJ hsJ
      have hadmD : ∀ ι ∈ J \ Iq, Admissible hD RW 𝔔 (ω ι).X Φ := fun ι hι => hadmJ ι hι.1
      have hE : ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z, ‖entry (A - ∑' ι : Iq, K ι.1 Φ) c c' Z‖ ≤
          countND RW * CU * Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) *
            Real.exp (-(δU / 2 * (WT).dF (cm c) (cm c'))) * ‖Z‖ := fun c hc c' hc' Z => by
        rw [hdiff]
        have h := partial_entry_gen hsep hδU.le hCU hK (J \ Iq) Φ hadmD c c' Z
          (X0 := Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) *
            Real.exp (-(δU / 2 * (WT).dF (cm c) (cm c'))) * ‖Z‖) (by positivity) (fun ι hι _ => by
            have h1 := hlong q.1 q.2 hqn ι hι.2 Φ (hadmJ ι hι.1) c hc c' hc' Z
            have hdF := dF_le_dist (ω ι) (cm c) (cm c')
            have he : Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) ≤
                Real.exp (-(δU / 2 * (WT).dF (cm c) (cm c'))) := Real.exp_le_exp.2 (by nlinarith)
            calc ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) *
                  Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := h1
              _ ≤ b ι * Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) *
                  Real.exp (-(δU / 2 * (WT).dF (cm c) (cm c'))) * ‖Z‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
                    (mul_nonneg (hK.b_nonneg ι) (Real.exp_pos _).le)) (norm_nonneg Z)
              _ = b ι * (Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) *
                  Real.exp (-(δU / 2 * (WT).dF (cm c) (cm c'))) * ‖Z‖) := by ring)
        exact h.trans (le_of_eq (by ring))
      -- the row sums over `S_□`
      have hrow : ∀ c ∈ Sq, ∑ c' ∈ Finset.univ.filter (· ∈ Sq), Real.exp (-(δU / 2 * (WT).dF (cm c) (cm c'))) ≤
          4 * ((WT).toContSeq).c1 (1 / 2) (δU / 2) := fun c hc => by
        have h := row_sum_dF Sset n hRn hRM (half_pos hδU) hr1 c (hSqS c hc)
        have h1 : ∑ c' ∈ Finset.univ.filter (· ∈ Sq), Real.exp (-(δU / 2 * (WT).dF (cm c) (cm c'))) ≤
            ∑ c' ∈ Finset.univ.filter (· ∈ Sq), Real.exp (-(δU / 2 / 2 * (WT).dF (cm c) (cm c'))) :=
          Finset.sum_le_sum fun c' _ => Real.exp_le_exp.2 (by
            have := (WT).dF_nonneg (cm c) (cm c'); nlinarith)
        have h2 : ∑ c' ∈ Finset.univ.filter (· ∈ Sq), Real.exp (-(δU / 2 / 2 * (WT).dF (cm c) (cm c'))) ≤
            ∑ c' ∈ Finset.univ.filter (· ∈ Sset), Real.exp (-(δU / 2 / 2 * (WT).dF (cm c) (cm c'))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun c' hc' => Finset.mem_filter.2 ⟨Finset.mem_univ _,
            hSqS c' (Finset.mem_filter.1 hc').2⟩) fun _ _ _ => (Real.exp_pos _).le
        exact h1.trans (h2.trans h)
      have hsmall : Real.sqrt N * (countND RW * CU * Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) *
          (4 * ((WT).toContSeq).c1 (1 / 2) (δU / 2))) ≤ γf / 8 := by
        refine le_trans (le_of_eq ?_) hc1; ring
      have hadm' : Admissible hD RW 𝔔' (enl q.1 (RW + 9)) Φ := fun q' r hq' hr hsub =>
        hX' q' r (hΦ q' r hq' hr (hsub.trans (hY q.1 q.2 hqn hne')))
      have hcb := ulp_cube (G := G) Sq A (∑' ι : Iq, K ι.1 Φ) (by positivity)
        (hpos q.1 q.2 hqn Φ hadm') hE hrow hsmall ν hνL hνSq
      -- back to the bonds of `S`
      have hRsq : ∑ c ∈ Finset.univ.filter (· ∈ Sq), ntr ((ν c)ᴴ * A ν c) = ∑ c ∈ Rf, ntr ((ν c)ᴴ * A ν c) := by
        refine Finset.sum_subset (fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hSqS c (Finset.mem_filter.1 hc).2⟩) fun c _ hc => ?_
        rw [hνSq c (fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), Matrix.conjTranspose_zero,
          Matrix.zero_mul]
        simp [ntr]
      rw [← hRsq, ← sum_hs2_filter Sset ν (fun c hc => hνR c (fun h => hc (Finset.mem_filter.1 h).2))]
      exact hcb
    · push_neg at hne
      have hν0 : ∀ c ∈ Rf, ν c = 0 := fun c hc => by
        by_cases hW : hWDir (WT) hM hR hD q.1 (cm c) = 0
        · simp only [hνdef, hW, Complex.ofReal_zero, zero_smul]
        · simp only [hνdef, hne c hc hW, smul_zero]
      have h1 : ∑ c ∈ Rf, hs2 (ν c) = 0 := Finset.sum_eq_zero fun c hc => by rw [hν0 c hc]; simp [hs2, ntr]
      have h2 : ∑ c ∈ Rf, ntr ((ν c)ᴴ * A ν c) = 0 := Finset.sum_eq_zero fun c hc => by
        rw [hν0 c hc, Matrix.conjTranspose_zero, Matrix.zero_mul]; simp [ntr]
      rw [h1, h2]; simp
  -- the double commutators
  have hdc := ulp_dc hD hsep Sset n hRn A hCU hδU hentA hr1 hc2 μ
  have hsumQ : ∀ c ∈ Rf, ∑ q ∈ (Finset.univ : Finset {q : Cube (WT) hM hR //
      (toDomainsDirichlet (WT) hM hR hD).InD q}), hWDir (WT) hM hR hD q.1 (cm c) ^ 2 = 1 := fun c hc => by
    obtain ⟨b, hb, hbc⟩ := (Finset.mem_filter.1 hc).2
    exact hWDir_sum_D (x := cm c) hD (cm_mem_of_retained (retained_of_fromBO hn (stepIn_walk hmw hC hn hR)
      ⟨b, Set.sdiff_subset (hSb hb), hbc⟩))
  have hdc' : ‖∑ c ∈ Rf, ∑ c' ∈ Rf, ((1 / 2 * ∑ q ∈ (Finset.univ : Finset {q : Cube (WT) hM hR //
      (toDomainsDirichlet (WT) hM hR hD).InD q}), (hWDir (WT) hM hR hD q.1 (cm c) -
        hWDir (WT) hM hR hD q.1 (cm c')) ^ 2 : ℝ) : ℂ) *
        ntr ((μ c)ᴴ * entryL A c c' (μ c'))‖ ≤ γf / 8 * ∑ c ∈ Rf, hs2 (μ c) := hdc
  have hglue : (5 / 8 * γf - γf / 8) * ∑ c ∈ Rf, hs2 (μ c) ≤
      (∑ c ∈ Rf, ∑ c' ∈ Rf, ntr ((μ c)ᴴ * entryL A c c' (μ c'))).re :=
    ulp_glue Rf (Finset.univ : Finset {q : Cube (WT) hM hR // (toDomainsDirichlet (WT) hM hR hD).InD q})
      (fun q c => hWDir (WT) hM hR hD q.1 (cm c)) hsumQ (entryL A) μ (a := 5 / 8 * γf) (b := γf / 8) hcube hdc'
  -- the part of the second entry
  have hrowI : ∀ c ∈ Rf, ∑ c' ∈ Rf, Real.exp (-(δI * (WT).dF (cm c) (cm c'))) ≤
      4 * ((WT).toContSeq).c1 (1 / 2) δI := fun c hc => by
    refine le_trans (Finset.sum_le_sum fun c' _ => Real.exp_le_exp.2 ?_)
      (row_sum_dF Sset n hRn hRM hδI hr2 c (Finset.mem_filter.1 hc).2)
    have := (WT).dF_nonneg (cm c) (cm c')
    nlinarith
  have hsmallI : Real.sqrt N * (countND RW * CIγ * (4 * ((WT).toContSeq).c1 (1 / 2) δI)) ≤ γf / 8 := by
    nlinarith only [hc3]
  have hI := ulp_small_part Rf A' (by positivity) hentA' hrowI hsmallI μ
  -- the sum
  rw [sum_hs2_filter Sset μ hμ, ← hRf, hsplit, Complex.add_re, hpair A, hpair A']
  have h2 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hI)
  have hS0 : 0 ≤ ∑ c ∈ Rf, hs2 (μ c) := Finset.sum_nonneg fun c _ => hs2_nonneg _
  linarith

end Main

end WalkFamilies
end CoreLean
