module

public import CoreLean.DPA1
public import CoreLean.SF4
public import CoreLean.LAA2StepIII
public import CoreLean.LAFieldConfig

@[expose] public section

/-! # The bounds of the field with respect to the real part of the configuration

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds": "By Lemma
`lem:step-field`(ii) and (iii), with `i = j`, `S = X ⊂ X̂ ⊂ Y(σ)`, and `α = α'₁` or `0`, the field `𝓗` satisfies the
first three bounds of `eq:direct-field`". The bounds `eq:direct-field` of Corollary `cor:direct-terms` are formed with
the transports and the covariant differences of the real part `U` of the representative `(𝐔, 𝐉)`, `𝐔 = e^{ia₀A'}U`;
`lem:step-field`(ii) gives them with those of `𝐔`, and `lem:step-field`(iii) passes from `𝐔` to `U` at the price of the
factor `2`.
* `shortest_pairBox_off`: a shortest path between the two sites of a pair runs, with its translate by an offset of `O`,
  in the box `pairBox O` of the pair (`valMinAbs_between`, `mem_pairBox_of'`).
* `FieldBounds.of_pointwise_plaq'`: `FieldBounds.of_pointwise_plaq` with the Hölder quotients asked only along the paths
  whose translates by `e_μ` run in `X` too (the form of the conclusions of `step_field_iii_plaq`).
* `FieldBounds.of_yNorm_real`: if the `y`-norms of the blocks of the sites of `X` bound `𝓗` with respect to
  `𝐔 = e^{ia₀A'}U` (as in `FieldBounds.of_yNorm`), `U` a gauge field and `a_i|A'| ⩽ α`, `a_i²|∇_UA'| ⩽ α ⩽ 1/88` at the
  bonds and at the plaquettes of `X`, then `𝓗` has the bounds `FieldBounds` with respect to `U` with the number `2η`
  (`step_field_ii`, `step_field_iii_plaq`, `FieldBounds.of_pointwise_plaq'`).
* `moved_hol_le_two`: the transports of `𝐔` along the paths of at most `L^i` bonds in `X` change the norm by at most `2`
  when `a_i|A'| ⩽ α ⩽ 1/88` at the bonds of `X` (`norm_Ad_hol_moved_le`).
* `shortest_pairBox_off`, `FieldBounds.of_pointwise_plaq'`, `FieldBounds.of_yNorm_real`, `moved_hol_le_two`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **A shortest path and its translate by an offset `o ∈ O`, `0 ⩽ o ⩽ 2`, run in the box `pairBox O` of its ends**, for
`4(|x − x'|₁ + 2) < N₀`. -/
theorem shortest_pairBox_off (S : SeqDom) {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {o : Fin 4 → ℤ} (ho : o ∈ O)
    (hor : ∀ κ, 0 ≤ o κ ∧ o κ ≤ 2) {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))}
    (hγ : Transports.IsShortest x x' γ) (hn : 4 * (Blocks.d1 x x' + 2) < SequenceAverages.N0 S) :
    ∀ b ∈ γ, S.ef (offSite S b.site o) ∈ pairBox S O hO x x' ∧ S.ef (offSite S b.plus o) ∈ pairBox S O hO x x' := by
  have key : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' → S.ef (offSite S p o) ∈ pairBox S O hO x x' := by
    intro p hp
    refine mem_pairBox_of' S hO fun ν => ?_
    set d := (x' ν - x ν).valMinAbs with hd
    set δ := (p ν - x ν).valMinAbs with hδ
    have hbet := valMinAbs_between (Transports.coord_between hp ν)
      (lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Blocks.cd_le_d1 x x' ν)) (by omega))
    have hdd : d.natAbs ≤ Blocks.d1 x x' := by
      have h1 := Blocks.cd_le_d1 x' x ν
      rw [Transports.d1_comm x' x] at h1
      exact h1
    have e : offSite S p o ν - x ν = ((δ + o ν : ℤ) : ZMod (SequenceAverages.N0 S)) := by
      have eδ : p ν - x ν = ((δ : ℤ) : ZMod (SequenceAverages.N0 S)) := (ZMod.coe_valMinAbs _).symm
      simp only [offSite, Pi.add_apply]
      push_cast
      rw [← eδ]
      ring
    have hor' := hor ν
    have hb1 : min 0 d ≤ δ := hbet.1
    have hb2 : δ ≤ max 0 d := hbet.2
    have hm1 : -(d.natAbs : ℤ) ≤ min 0 d := by
      rcases le_total 0 d with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    have hm2 : max 0 d ≤ (d.natAbs : ℤ) := by
      rcases le_total 0 d with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have hdd' : (d.natAbs : ℤ) ≤ (Blocks.d1 x x' : ℤ) := by exact_mod_cast hdd
    rw [e, Blocks.valMinAbs_intCast (by omega) (by omega)]
    have h1 : O.inf' hO (fun o => o ν) ≤ o ν := Finset.inf'_le (fun o : Fin 4 → ℤ => o ν) ho
    have h2 : o ν ≤ O.sup' hO (fun o => o ν) := Finset.le_sup' (fun o : Fin 4 → ℤ => o ν) ho
    constructor
    · linarith only [hb1, h1]
    · linarith only [hb2, h2]
  intro b hb
  obtain ⟨h1, h2⟩ := Transports.between_of_shortest hγ b hb
  exact ⟨key _ h1, key _ h2⟩

omit [NeZero N] in
/-- **`FieldBounds` on `X` from the pointwise bounds**, the Hölder quotients asked along the shortest paths in `X` whose
translates by `e_μ` lie in `X` (see the module documentation). -/
theorem FieldBounds.of_pointwise_plaq' {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U : Config N (SequenceAverages.N0 S)} {β h : ℝ} {H : Form1 N (SequenceAverages.N0 S)} (hh : 0 ≤ h)
    (hN : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hB1 : ∀ μ y, y ∈ fineSet S X → sp S.L S.k j * ‖H μ y‖ ≤ h)
    (hB2 : ∀ μ ν y, y ∈ fineSet S X → y + unit _ μ ∈ fineSet S X →
      sp S.L S.k j ^ 2 * ‖Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) y‖ ≤ h)
    (hB3 : ∀ μ ν x x' (γ : List (Bond (SequenceAverages.N0 S))), x ∈ fineSet S X → x' ∈ fineSet S X →
      x + unit _ μ ∈ fineSet S X → x' + unit _ μ ∈ fineSet S X → x ≠ x' →
      a0 S * Blocks.d1 x x' ≤ sp S.L S.k j → Transports.IsShortest x x' γ →
      (∀ b ∈ γ, b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X ∧ b.site + unit _ μ ∈ fineSet S X ∧
        b.plus + unit _ μ ∈ fineSet S X) →
      sp S.L S.k j ^ 2 * ‖Ad (U.hol γ) (Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) x') - Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) x‖ ≤
        h * (a0 S * Blocks.d1 x x' / sp S.L S.k j) ^ β) :
    FieldBounds S X j U β h H := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsp2 : 0 < sp S.L S.k j ^ 2 := by positivity
  have ha0 := a0_pos S
  have hspa : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := WalkFamilies.sp_eq_a0 j
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [← le_div_iff₀' hsp]
    refine (supOn_le_iff (div_nonneg hh hsp.le)).2 fun q hq => ?_
    rw [le_div_iff₀' hsp]
    exact hB1 q.1 q.2 hq.1
  · rw [← le_div_iff₀' hsp2]
    refine (supOn_le_iff (div_nonneg hh hsp2.le)).2 fun q hq => ?_
    rw [le_div_iff₀' hsp2]
    exact hB2 q.1 q.2.1 q.2.2 hq.1 hq.2.1
  · rw [← le_div_iff₀' hsp2]
    refine (holderNormOn_le_iff (div_nonneg hh hsp2.le)).2 fun ι x x' γ hP hne hd hγ => ?_
    obtain ⟨μ, ν⟩ := ι
    have hd0 : 0 < Blocks.d1 x x' := by
      by_contra h0
      push Not at h0
      exact hne (Transports.eq_of_d1_eq_zero (by omega))
    have hdpos : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := div_pos (by exact_mod_cast hd0) hLj
    have hN' : 4 * (Blocks.d1 x x' + 2) < SequenceAverages.N0 S := by
      have := Nat.mul_le_mul_left 4 (Nat.add_le_add_right hd 2); omega
    have hc := squareOffsets_range μ ν
    have mμ : Pi.single μ 1 ∈ squareOffsets μ ν := by simp [squareOffsets]
    have m0 : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
    have hpath0 := shortest_pairBox_off S (squareOffsets_nonempty μ ν) m0 (hc _ m0) hγ hN'
    have hpathμ := shortest_pairBox_off S (squareOffsets_nonempty μ ν) mμ (hc _ mμ) hγ hN'
    have hN2 : 2 * (Blocks.d1 x x' + 2) < SequenceAverages.N0 S := by omega
    have hN4 : 4 < SequenceAverages.N0 S := by omega
    have l0 := hP (corner_mem_pairBox_left S (squareOffsets_nonempty μ ν) m0 (hc _ m0) hN4 x x')
    have lμ := hP (corner_mem_pairBox_left S (squareOffsets_nonempty μ ν) mμ (hc _ mμ) hN4 x x')
    have r0 := hP (corner_mem_pairBox_right S (squareOffsets_nonempty μ ν) m0 (hc _ m0) x x' hN2)
    have rμ := hP (corner_mem_pairBox_right S (squareOffsets_nonempty μ ν) mμ (hc _ mμ) x x' hN2)
    rw [offSite_zero] at l0 r0
    rw [offSite_single] at lμ rμ
    have hdd : a0 S * Blocks.d1 x x' ≤ sp S.L S.k j := by
      rw [hspa]
      have h1 : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
      have h2 := mul_le_mul_of_nonneg_right h1 ha0.le
      linarith only [h2]
    have hpath : ∀ b ∈ γ, b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X ∧ b.site + unit _ μ ∈ fineSet S X ∧
        b.plus + unit _ μ ∈ fineSet S X := by
      intro b hbγ
      have e0 := hpath0 b hbγ
      have eμ := hpathμ b hbγ
      rw [offSite_zero, offSite_zero] at e0
      rw [offSite_single, offSite_single] at eμ
      exact ⟨hP e0.1, hP e0.2, hP eμ.1, hP eμ.2⟩
    have hb := hB3 μ ν x x' γ l0 r0 lμ rμ hne hdd hγ hpath
    have hq : a0 S * Blocks.d1 x x' / sp S.L S.k j = (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := by
      rw [hspa]; field_simp
    rw [hq] at hb
    have hrp : 0 < ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) := Real.rpow_pos_of_pos hdpos _
    rw [le_div_iff₀' hsp2]
    calc sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H (μ, ν) x') - Transports.gradU (aC S) U H (μ, ν) x‖)
        = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * (sp S.L S.k j ^ 2 *
          ‖Ad (U.hol γ) (Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) x') - Dfw ((a0 S : ℝ) : ℂ) U μ (H ν) x‖) := by
          simp only [Transports.gradU]
          show _ = _ * (_ * ‖Ad (U.hol γ) (Dfw (aC S) U μ (H ν) x') - Dfw (aC S) U μ (H ν) x‖)
          ring
      _ ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * (h * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β) :=
          mul_le_mul_of_nonneg_left hb hrp.le
      _ = h := by
          rw [mul_comm h, ← mul_assoc, ← Real.rpow_add hdpos, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **The bounds `FieldBounds` with respect to the real part of the configuration** (see the module documentation):
`lem:step-field`(ii) and (iii), with `𝐔 = e^{ia₀A'}U`. -/
theorem FieldBounds.of_yNorm_real {S : SeqDom} (hL9 : 9 ≤ S.L) {X : Set (Tor (ellT S.L S.mT))} {i : ℕ}
    {U : Config N (SequenceAverages.N0 S)} (hU : U.IsGaugeField) {A' H : Form1 N (SequenceAverages.N0 S)}
    {β η α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη : 0 ≤ η) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 88)
    (hN : 4 * (S.L ^ i + 2) < SequenceAverages.N0 S)
    (hj : ∀ x ∈ fineSet S X, i ≤ S.toDomSeq.sc x ∧ 1 ≤ S.toDomSeq.sc x)
    (hK : ∀ x ∈ fineSet S X, sp S.L S.k i / WalkLocal.vectorBlockSpacing S x *
      WalkFamilies.yNorm (AverageHolo.moveC U (((a0 S : ℝ) : ℂ) • A')) β H (WalkFamilies.blkPt x) ≤ η / 5)
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 S)), (∀ b ∈ γ', b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X) →
      γ'.length ≤ S.L ^ i → ∀ Z : Matrix (Fin N) (Fin N) ℂ,
        ‖Ad ((AverageHolo.moveC U (((a0 S : ℝ) : ℂ) • A')).hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hA1 : ∀ μ y, y ∈ fineSet S X → y + unit _ μ ∈ fineSet S X → sp S.L S.k i * ‖A' μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ fineSet S X → y + unit _ κ ∈ fineSet S X → y + unit _ μ ∈ fineSet S X →
      y + unit _ κ + unit _ μ ∈ fineSet S X → sp S.L S.k i ^ 2 * ‖Dfw ((a0 S : ℝ) : ℂ) U κ (A' μ) y‖ ≤ α) :
    FieldBounds S X i U β (2 * η) H := by
  set Ub := AverageHolo.moveC U (((a0 S : ℝ) : ℂ) • A') with hUb
  have hN0 : 4 * S.L ^ i < SequenceAverages.N0 S := by omega
  obtain ⟨h1, h2⟩ := WalkFamilies.step_field_ii hL9 Ub hβ0 H i (fineSet S X) hj hK hAd
  have ha0 := a0_pos S
  have hspa : sp S.L S.k i = (S.L : ℝ) ^ i * a0 S := WalkFamilies.sp_eq_a0 i
  have hLi : (1 : ℝ) ≤ (S.L : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hLi0 : (0 : ℝ) < (S.L : ℝ) ^ i := by linarith only [hLi]
  have ha : a0 S ≤ sp S.L S.k i := by
    rw [hspa]
    have := mul_le_mul_of_nonneg_right hLi ha0.le
    linarith only [this]
  -- `a₀|γ| ⩽ a_i` iff `|γ| ⩽ L^i`
  have hlen : ∀ m : ℕ, a0 S * m ≤ sp S.L S.k i → m ≤ S.L ^ i := fun m hm => by
    rw [hspa] at hm
    have h3 : (m : ℝ) * a0 S ≤ (S.L : ℝ) ^ i * a0 S := by linarith only [hm]
    have h4 : (m : ℝ) ≤ (S.L : ℝ) ^ i := le_of_mul_le_mul_right h3 ha0
    exact_mod_cast h4
  have hq : ∀ m : ℕ, a0 S * m / sp S.L S.k i = (m : ℝ) / (S.L : ℝ) ^ i := fun m => by
    rw [hspa]; field_simp
  obtain ⟨c1, c2, c3⟩ := Transports.step_field_iii_plaq (X := fineSet S X) (η := a0 S) (a := sp S.L S.k i)
    (α := α) (β := β) (η' := η) ha0 ha hβ1 hα0 hα hη U Ub hU A' H
    (fun μ y _ _ => rfl) hA1 hA2
    (fun μ y hy => (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ => H μ y) μ)
      (Lattices.sp_pos (k := S.k) S.Lpos i).le).trans (h1 y hy).1)
    (fun μ ν y hy _ => (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun ι : Fin 4 × Fin 4 =>
      Dfw (PairConcrete.aC S) Ub ι.1 (H ι.2) y) (μ, ν)) (sq_nonneg _)).trans (h1 y hy).2)
    (fun μ ν x x' γ hx hx' _ _ hne hd hγ hγX => by
      have h := h2 (μ, ν) x x' γ hx hx' hne (hlen _ hd) hγ fun b hb => ⟨(hγX b hb).1, (hγX b hb).2.1⟩
      rw [hq]; exact h)
    (fun γ' hγ' hl Z => hAd γ' hγ' (hlen _ hl) Z)
  refine FieldBounds.of_pointwise_plaq' (by linarith only [hη]) hN (fun μ y hy => ?_) (fun μ ν y hy hy' => ?_)
    (fun μ ν x x' γ hx hx' hxe hx'e hne hd hγ hγX => c3 μ ν x x' γ hx hx' hxe hx'e hne hd hγ hγX)
  · have := c1 μ y hy; linarith only [this, hη]
  · have := c2 μ ν y hy hy'; linarith only [this, hη]

omit [NeZero N] in
/-- **The transports of `𝐔 = e^{ia₀A'}U` along the paths of at most `L^i` bonds in `X` change the norm by at most `2`**,
`U` a gauge field and `a_i|A'| ⩽ α ⩽ 1/88` at the sites of `X` (`norm_Ad_hol_moved_le`: the factor is at most
`e^{2a₀|γ|α/a_i} ⩽ e^{2α} ⩽ 2`). -/
theorem moved_hol_le_two {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {i : ℕ} {U : Config N (SequenceAverages.N0 S)}
    (hU : U.IsGaugeField) {A' : Form1 N (SequenceAverages.N0 S)} {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 88)
    (hA1 : ∀ μ y, y ∈ fineSet S X → y + unit _ μ ∈ fineSet S X → sp S.L S.k i * ‖A' μ y‖ ≤ α) :
    ∀ γ' : List (Bond (SequenceAverages.N0 S)), (∀ b ∈ γ', b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X) →
      γ'.length ≤ S.L ^ i → ∀ Z : Matrix (Fin N) (Fin N) ℂ,
        ‖Ad ((AverageHolo.moveC U (((a0 S : ℝ) : ℂ) • A')).hol γ') Z‖ ≤ 2 * ‖Z‖ := by
  intro γ' hγ' hl Z
  have ha0 := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos i
  have hspa : sp S.L S.k i = (S.L : ℝ) ^ i * a0 S := WalkFamilies.sp_eq_a0 i
  set δ := a0 S * α / sp S.L S.k i with hδd
  have hδ0 : 0 ≤ δ := by positivity
  have hsite : ∀ μ y, y ∈ fineSet S X → y + unit _ μ ∈ fineSet S X → ‖(((a0 S : ℝ) : ℂ) • A') μ y‖ ≤ δ :=
      fun μ y hy hy' => by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, hδd,
      le_div_iff₀ hsp]
    have := mul_le_mul_of_nonneg_left (hA1 μ y hy hy') ha0.le
    linarith only [this]
  have hb : ∀ b ∈ γ', ‖(((a0 S : ℝ) : ℂ) • A') b.dir (if b.pos then b.site else b.site - unit _ b.dir)‖ ≤ δ := by
    intro b hbγ
    by_cases hp : b.pos
    · rw [if_pos hp]
      have h2 := (hγ' b hbγ).2
      have e : b.plus = b.site + unit _ b.dir := by simp [Bond.plus, hp]
      rw [e] at h2
      exact hsite _ _ (hγ' b hbγ).1 h2
    · rw [if_neg hp]
      have h2 := (hγ' b hbγ).2
      have h1 := (hγ' b hbγ).1
      have e : b.plus = b.site - unit _ b.dir := by simp [Bond.plus, hp]
      rw [e] at h2
      exact hsite _ _ h2 (by rw [sub_add_cancel]; exact h1)
  have h := WalkLocal.norm_Ad_hol_moved_le U hU _ γ' hb Z
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  -- `2δ|γ'| ⩽ 2α < log 2`
  have hlen : (γ'.length : ℝ) ≤ (S.L : ℝ) ^ i := by exact_mod_cast hl
  have h1 : δ * γ'.length ≤ α := by
    rw [hδd, div_mul_eq_mul_div, div_le_iff₀ hsp, hspa]
    have h3 := mul_le_mul_of_nonneg_left hlen (mul_nonneg ha0.le hα0)
    linarith only [h3]
  have hl2 := Real.log_two_gt_d9
  have h4 : 2 * δ * γ'.length ≤ Real.log 2 := by linarith only [h1, hα, hl2]
  calc Real.exp (2 * δ * γ'.length) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h4
    _ = 2 := Real.exp_log (by norm_num)

end RetainedSmallField
end CoreLean
