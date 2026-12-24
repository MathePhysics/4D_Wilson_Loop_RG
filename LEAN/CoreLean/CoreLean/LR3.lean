module

public import CoreLean.LR2

@[expose] public section

/-! # `lem:restriction`, LR3: the restriction of the second entries and of the norms

The second and third properties after `def:local-divergence-form`: for `X ⊂ Y` and `j ≤ j'`, a form of the size `γ` at
scale `j'` on `Y` with respect to `U` is, on `X`, of the size `λ²γ` at scale `j`, `λ = a_j/a_{j'}`, with respect to
any field which agrees with `U` on the bonds of `X`, with the same forms `K`, `ψ`, `p` (`isOfSize_restrict`). The
plaquettes and interior bonds of `X` are those of `Y` (`plaqIn_mono`, `interior_mono`); `eq:divergence-form` at an
interior bond reads the field on bonds of `X` (`Ds2_D0_interior`); the suprema over `X` are at most those over `Y`
(`supOn_mono`); a pair of sites at a distance at most `a_j` contributes to `‖f‖^{(j)}_{β,X}` at most its contribution
to `‖f‖^{(j')}_{β,Y}`, with the transports along paths in the box of the pair (`holderNormOn_mono`, LR2); and
`a_j^k = λ^k a_{j'}^k` with `λ³ ≤ λ²` (`scaled_le`). The same holds for the bounds (ii) of `def:pair-space`
(`sup1On_restrict`, `supGradOn_restrict`).
* `plaqIn_mono`, `interior_mono`, `supOn_mono`, `holderNormOn_mono`, `scaled_le`, `Ds2_D0_interior`, `fourD1_lt`,
  `isOfSize_restrict`, `sup1On_restrict`, `supGradOn_restrict`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem supOn_mono {α : Type*} [Finite α] {P P' : α → Prop} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (h : ∀ a, P a → P' a) : supOn P f ≤ supOn P' f :=
  (supOn_le_iff (supOn_nonneg hf)).2 fun _ ha => le_supOn (h _ ha)

/-- **The Hölder numbers are monotone in the scale and in the set of pairs**, for transports which agree on the
paths of the pairs. -/
theorem holderNormOn_mono {n : ℕ} [NeZero n] {ι : Type*} [Finite ι] {L j j' : ℕ} (hL : 1 ≤ L) (hjj : j ≤ j')
    {U U' : Config N n} {β : ℝ} (hβ : 0 ≤ β) {f : ι → Site n → Mat} {P P' : ι → Site n → Site n → Prop}
    (h : ∀ i x x' γ, P i x x' → x ≠ x' → Blocks.d1 x x' ≤ L ^ j → Transports.IsShortest x x' γ →
      P' i x x' ∧ U.hol γ = U'.hol γ) :
    holderNormOn L j U β f P ≤ holderNormOn L j' U' β f P' := by
  refine (holderNormOn_le_iff holderNormOn_nonneg).2 fun i x x' γ hP hne hd hγ => ?_
  obtain ⟨hP', hhol⟩ := h i x x' γ hP hne hd hγ
  have hLj : L ^ j ≤ L ^ j' := Nat.pow_le_pow_right hL hjj
  have hd' : Blocks.d1 x x' ≤ L ^ j' := hd.trans hLj
  have hfin := Transports.holderTerms_finite.subset (holderTermsOn_subset L j' U' β f P')
  refine le_trans ?_ (le_csSup hfin.bddAbove ⟨i, x, x', γ, hP', hne, hd', hγ, rfl⟩)
  rw [hhol]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hL0' : (0 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hLj' : (L : ℝ) ^ j ≤ (L : ℝ) ^ j' := by exact_mod_cast hLj
  by_cases hd0 : (Blocks.d1 x x' : ℝ) = 0
  · simp [hd0]
  · have hdpos : (0 : ℝ) < Blocks.d1 x x' := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hd0)
    have h1 : (Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j' ≤ (Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j :=
      div_le_div_of_nonneg_left hdpos.le hL0 hLj'
    have h0 : 0 < (Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j' := div_pos hdpos (hL0.trans_le hLj')
    rw [Real.rpow_neg (h0.le.trans h1), Real.rpow_neg h0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h0 _) (Real.rpow_le_rpow h0.le h1 hβ)

/-- `a^k s ≤ (a/a')^k γ` from `a'^k s' ≤ γ` and `s ≤ s'`. -/
theorem scaled_le {a a' s s' γ : ℝ} (k : ℕ) (ha : 0 < a) (ha' : 0 < a') (hs : 0 ≤ s) (hss : s ≤ s')
    (h : a' ^ k * s' ≤ γ) : a ^ k * s ≤ (a / a') ^ k * γ := by
  have e : a ^ k * s = (a / a') ^ k * (a' ^ k * s) := by rw [div_pow]; field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left hss (by positivity)).trans h

variable (S : SeqDom)

theorem plaqIn_mono {W W' : Set (Site (SequenceAverages.N0 S))} (hW : W ⊆ W') {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h : PlaqIn W μ ν x) : PlaqIn W' μ ν x :=
  ⟨hW h.1, hW h.2.1, hW h.2.2.1, hW h.2.2.2⟩

theorem interior_mono {W W' : Set (Site (SequenceAverages.N0 S))} (hW : W ⊆ W') {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h : IsInteriorBond S W μ x) : IsInteriorBond S W' μ x :=
  ⟨⟨hW h.1.1, hW h.1.2⟩, fun ν hν => ⟨plaqIn_mono S hW (h.2 ν hν).1, plaqIn_mono S hW (h.2 ν hν).2⟩⟩

/-- **`eq:divergence-form` at an interior bond reads the field on the bonds of the set.** -/
theorem Ds2_D0_interior {W : Set (Site (SequenceAverages.N0 S))} {U U' : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ y, y ∈ bondsOf W μ → U' μ y = U μ y) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hI : IsInteriorBond S W μ x) (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) :
    Ds2 (aC S) U' K μ x = Ds2 (aC S) U K μ x ∧ D0 (aC S) U' ψ μ x = D0 (aC S) U ψ μ x := by
  constructor
  · unfold Ds2
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hν
    · have h2 : (x - unit _ ν) ∈ W := ((hI.2 ν hν).2).1
      have hp : Bond.plus ⟨x, ν, false⟩ = x - unit _ ν := by simp [Bond.plus]
      have hv := val_eq_of_ends S hU (b := ⟨x, ν, false⟩) hI.1.1 (by rw [hp]; exact h2)
      unfold Dbw
      rw [hv]
    · rfl
  · unfold D0 Dfw
    rw [hU μ x hI.1]

/-- `4|x − x'|₁ < n` for the pairs of the Hölder numbers at the scales `j ≤ k`. -/
theorem fourD1_lt {j : ℕ} (hjk : j ≤ S.k) {x x' : Site (SequenceAverages.N0 S)} (hd : Blocks.d1 x x' ≤ S.L ^ j) :
    4 * Blocks.d1 x x' < SequenceAverages.N0 S := by
  have hN := SequenceAverages.N0_eq S
  have hL := S.three_le_L
  have h1 : S.L ^ j ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos hjk
  have h2 : 3 ≤ S.L ^ S.mT := le_trans hL (Nat.le_self_pow (by have := S.one_le_mT; omega) _)
  have h3 : S.L ^ (S.mT + S.k) = S.L ^ S.mT * S.L ^ S.k := pow_add _ _ _
  have h4 : 0 < S.L ^ S.k := by positivity
  have key : 4 * Blocks.d1 x x' < 2 * S.L ^ (S.mT + S.k) := by rw [h3]; nlinarith
  exact lt_of_lt_of_eq key hN.symm

/-- **The restriction of a second entry** (the second and third properties after `def:local-divergence-form`). -/
theorem isOfSize_restrict {G : GaugeGroup N} (hG : G.LieInput) {βd : ℝ} (hβ : 0 ≤ βd)
    {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {j j' : ℕ} (hjj : j ≤ j') (hj'k : j' ≤ S.k)
    {U U' : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = U μ x)
    {J J' : Form1 N (SequenceAverages.N0 S)} (hJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → J' μ x = J μ x) {γ : ℝ}
    (h : IsOfSize S hG βd Y U j' γ J) :
    IsOfSize S hG βd X U' j ((sp S.L S.k j / sp S.L S.k j') ^ 2 * γ) J' := by
  obtain ⟨hγ, K, ψ, p, hD⟩ := h
  have hf : fineSet S X ⊆ fineSet S Y := preimage_mono hXY
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsj' := Lattices.sp_pos (k := S.k) S.Lpos j'
  have hlam1 : sp S.L S.k j / sp S.L S.k j' ≤ 1 := by
    rw [div_le_one hsj']
    unfold sp; gcongr
    all_goals first | exact hjj | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos
  have hlam0 : 0 ≤ sp S.L S.k j / sp S.L S.k j' := (div_pos hsj hsj').le
  have hjk : j ≤ S.k := hjj.trans hj'k
  have hhol : ∀ (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty), (0 : Fin 4 → ℤ) ∈ O →
      ∀ x x' γ, pairBox S O hO x x' ⊆ X → Blocks.d1 x x' ≤ S.L ^ j → Transports.IsShortest x x' γ →
        pairBox S O hO x x' ⊆ Y ∧ U'.hol γ = U.hol γ :=
    fun O hO h0 x x' γ hbox hd hγ' =>
      ⟨hbox.trans hXY, hol_of_pairBox S hO h0 hγ' (fourD1_lt S hjk hd) hbox hU⟩
  have h0sq : ∀ μ ν, (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := fun μ ν => by simp [squareOffsets]
  have h0site : (0 : Fin 4 → ℤ) ∈ siteOffsets := by simp [siteOffsets]
  refine ⟨by positivity, K, ψ, p,
    { K_mem := fun μ ν x hne hP => hD.K_mem μ ν x hne (plaqIn_mono S hf hP)
      ψ_mem := fun x hx => hD.ψ_mem x (hf hx)
      p_mem := fun μ x hI => hD.p_mem μ x (interior_mono S hf hI)
      eq := fun μ x hI => ?_
      K_sup := ?_
      K_holder := ?_
      ψ_sup := ?_
      ψ_holder := ?_
      p_sup := ?_
      K_skew := fun μ ν x hne hP => hD.K_skew μ ν x hne (plaqIn_mono S hf hP) }⟩
  · obtain ⟨e1, e2⟩ := Ds2_D0_interior S hU hI K ψ
    rw [hJ μ x hI.1, hD.eq μ x (interior_mono S hf hI), e1, e2]
  · exact scaled_le 2 hsj hsj' (supOn_nonneg fun _ => norm_nonneg _)
      (supOn_mono (fun _ => norm_nonneg _) fun q hq => ⟨hq.1, plaqIn_mono S hf hq.2⟩) hD.K_sup
  · exact scaled_le 2 hsj hsj' holderNormOn_nonneg
      (holderNormOn_mono S.Lpos hjj hβ fun q x x' γ hq _ hd hγ' =>
        let r := hhol _ _ (h0sq q.1 q.2) x x' γ hq.2 hd hγ'
        ⟨⟨hq.1, r.1⟩, r.2⟩) hD.K_holder
  · exact scaled_le 2 hsj hsj' (supOn_nonneg fun _ => norm_nonneg _)
      (supOn_mono (fun _ => norm_nonneg _) fun x hx => hf hx) hD.ψ_sup
  · exact scaled_le 2 hsj hsj' holderNormOn_nonneg
      (holderNormOn_mono S.Lpos hjj hβ fun _ x x' γ hq _ hd hγ' => hhol _ _ h0site x x' γ hq hd hγ') hD.ψ_holder
  · have h3 := scaled_le 3 hsj hsj' (supOn_nonneg fun _ => norm_nonneg _)
      (supOn_mono (fun _ => norm_nonneg _) fun q hq => interior_mono S hf hq) hD.p_sup
    refine h3.trans ?_
    apply mul_le_mul_of_nonneg_right _ hγ
    exact pow_le_pow_of_le_one hlam0 hlam1 (by norm_num)

/-- **The bound (ii) on the values of `A'` restricts.** -/
theorem sup1On_restrict {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {A A' : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A' μ x = A μ x) : sup1On S X A' ≤ sup1On S Y A := by
  have hf : fineSet S X ⊆ fineSet S Y := preimage_mono hXY
  refine (supOn_le_iff (supOn_nonneg fun _ => norm_nonneg _)).2 fun q hq => ?_
  rw [hA q.1 q.2 hq]
  exact le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S Y) q.1)
    (f := fun q => ‖A q.1 q.2‖) ⟨hf hq.1, hf hq.2⟩

/-- **The bound (ii) on the gradient of `A'` restricts.** -/
theorem supGradOn_restrict {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {U U' : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = U μ x) {A A' : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A' μ x = A μ x) : supGradOn S X U' A' ≤ supGradOn S Y U A := by
  have hf : fineSet S X ⊆ fineSet S Y := preimage_mono hXY
  refine (supOn_le_iff (supOn_nonneg fun _ => norm_nonneg _)).2 fun q hq => ?_
  obtain ⟨h0, hμ, hν, hμν⟩ := hq
  have e : Transports.gradU (aC S) U' A' (q.1, q.2.1) q.2.2 = Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2 := by
    have hνμ : q.2.2 + unit _ q.1 + unit _ q.2.1 ∈ fineSet S X := hμν
    simp only [Transports.gradU, Dfw]
    rw [hU q.1 q.2.2 ⟨h0, hμ⟩, hA q.2.1 q.2.2 ⟨h0, hν⟩, hA q.2.1 (q.2.2 + unit _ q.1) ⟨hμ, hνμ⟩]
  rw [e]
  exact le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      PlaqIn (fineSet S Y) q.1 q.2.1 q.2.2)
    (f := fun q => ‖Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2‖) ⟨hf h0, hf hμ, hf hν, hf hμν⟩

end RetainedSmallField
end CoreLean

end
