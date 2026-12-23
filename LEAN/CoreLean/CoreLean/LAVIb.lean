import CoreLean.LR3
import CoreLean.NearDerivDecay
import CoreLean.AA2a

/-! # `prop:localised-action`(vi), the hypothesis (c) at the scale of a term

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), "the constituents of the first two kinds": on the domain `X` of
a term at scale `j`, `X ⊂ Λ_j ⊂ Ω_j`, the units are at least `a_j`, so that the hypothesis (c) of (vi), the five
numbers `eq:local-divergence-size` formed at each site `x` with the unit `a(x)` (in Lean on the sites of `Y^∼`, as in
`lem:argument-admissible`, `LocalSizeAt`), gives the hypothesis (c) of `lem:regular-membership` at scale `j` on `X`:
`𝐉` is of the size `γ'₀` at scale `j` on `X` (`def:local-divergence-form`).

`isOfSize_of_localSize`: the suprema at scale `j` are at most those formed with `a(x)` since `a_j ⩽ a(x)` on `X`
(`sp_le_vectorBlockSpacing`); a term of the Hölder number at scale `j` of a pair `(x, x')` with its box in `X` is at
most `a(x)^{-2}γ'₀ ⩽ a_j^{-2}γ'₀`, since it is one of the terms at the scale `j(x) ⩾ j` of the pairs with the first
site `x` (`holderNormOn_mono`), the transports along its path being those of `U` (`hol_of_pairBox`); the identity
`𝐉 = D^*K + Dψ + p` at the interior bonds of `X` is that at the interior bonds of `Y`, read on the bonds of `X`
(`Ds2_D0_interior`).
* `isOfSize_of_localSize`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  WalkLocal

variable {N : ℕ} [NeZero N]

/-- `a_j^k·sup ≤ γ` from the bounds `a(x)^k‖f‖ ≤ γ` at points of `Ω_j`. -/
theorem sp_pow_supOn_le (S : SeqDom) {α : Type*} [Finite α] {P : α → Prop} {f : α → ℝ} {j k : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) (pt : α → Site (SequenceAverages.N0 S)) (hP : ∀ a, P a → S.ef (pt a) ∈ S.Ω j)
    (hf : ∀ a, P a → vectorBlockSpacing S (pt a) ^ k * f a ≤ γ) (hf0 : ∀ a, 0 ≤ f a) :
    sp S.L S.k j ^ k * supOn P f ≤ γ := by
  have hl := Lattices.sp_pos (k := S.k) S.Lpos j
  have hlk : 0 < sp S.L S.k j ^ k := pow_pos hl k
  have hsup : supOn P f ≤ γ / sp S.L S.k j ^ k := by
    refine (supOn_le_iff (div_nonneg hγ hlk.le)).2 fun a ha => ?_
    rw [le_div_iff₀ hlk]
    have h1 := WalkFamilies.sp_le_vectorBlockSpacing S (x := pt a) (hP a ha)
    have h2 : sp S.L S.k j ^ k ≤ vectorBlockSpacing S (pt a) ^ k := pow_le_pow_left₀ hl.le h1 k
    calc f a * sp S.L S.k j ^ k ≤ f a * vectorBlockSpacing S (pt a) ^ k := mul_le_mul_of_nonneg_left h2 (hf0 a)
      _ = vectorBlockSpacing S (pt a) ^ k * f a := mul_comm _ _
      _ ≤ γ := hf a ha
  have := mul_le_mul_of_nonneg_left hsup hlk.le
  rwa [mul_div_cancel₀ _ hlk.ne'] at this

/-- The first site of a pair lies in its box. -/
theorem self_mem_pairBox (S : SeqDom) {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (h0 : (0 : Fin 4 → ℤ) ∈ O)
    (x x' : Site (SequenceAverages.N0 S)) : S.ef x ∈ pairBox S O hO x x' :=
  mem_pairBox_of S hO h0 fun ν => by simp

/-- `a_j²` times a Hölder number at scale `j` over the pairs with boxes in `X ⊂ Ω_j` is at most `γ` if, for every site `x`
of `X`, `a(x)²` times the Hölder number at the scale `j(x)` of the pairs with the first site `x` and boxes in `W ⊃ X` is
at most `γ`, the transports along the paths of the pairs being those of `U`. -/
theorem sp_sq_holderNormOn_le (S : SeqDom) {ι : Type*} [Finite ι] {j : ℕ} {U U' : Config N (SequenceAverages.N0 S)}
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
    {X : Set (Tor (ellT S.L S.mT))} (hXj : ∀ x ∈ fineSet S X, S.ef x ∈ S.Ω j)
    {P P' : ι → Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → Prop}
    (hPX : ∀ i x x', P i x x' → x ∈ fineSet S X)
    (hPP : ∀ i x x' γ, P i x x' → Blocks.d1 x x' ≤ S.L ^ j → Transports.IsShortest x x' γ →
      P' i x x' ∧ U'.hol γ = U.hol γ)
    (hloc : ∀ x ∈ fineSet S X, vectorBlockSpacing S x ^ 2 *
      holderNormOn S.L (S.toDomSeq.sc x) U β f (fun i y y' => y = x ∧ P' i y y') ≤ γ) :
    sp S.L S.k j ^ 2 * holderNormOn S.L j U' β f P ≤ γ := by
  have hl := Lattices.sp_pos (k := S.k) S.Lpos j
  have hl2 : 0 < sp S.L S.k j ^ 2 := pow_pos hl 2
  have hH : holderNormOn S.L j U' β f P ≤ γ / sp S.L S.k j ^ 2 := by
    refine (holderNormOn_le_iff (div_nonneg hγ hl2.le)).2 fun i x x' γ' hP hne hd hγ' => ?_
    have hx := hPX i x x' hP
    have hjx : j ≤ S.toDomSeq.sc x := (S.toDomSeq.mem_iff x j).1 (hXj x hx)
    -- the term is one of the Hölder number at scale `j` of the pairs with the first site `x`
    have hfin := Transports.holderTerms_finite.subset
      (holderTermsOn_subset S.L j U' β f (fun i y y' => y = x ∧ P i y y'))
    have h1 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U'.hol γ') (f i x') - f i x‖ ≤
        holderNormOn S.L j U' β f (fun i y y' => y = x ∧ P i y y') :=
      le_csSup hfin.bddAbove ⟨i, x, x', γ', ⟨rfl, hP⟩, hne, hd, hγ', rfl⟩
    have h2 : holderNormOn S.L j U' β f (fun i y y' => y = x ∧ P i y y') ≤
        holderNormOn S.L (S.toDomSeq.sc x) U β f (fun i y y' => y = x ∧ P' i y y') :=
      holderNormOn_mono S.Lpos hjx hβ fun i y y' γ'' hyP _ hd' hγ'' =>
        let r := hPP i y y' γ'' hyP.2 hd' hγ''
        ⟨⟨hyP.1, r.1⟩, r.2⟩
    have h3 := hloc x hx
    have hax := WalkFamilies.sp_le_vectorBlockSpacing S (x := x) (hXj x hx)
    have hax2 : sp S.L S.k j ^ 2 ≤ vectorBlockSpacing S x ^ 2 := pow_le_pow_left₀ hl.le hax 2
    have hH0 := holderNormOn_nonneg (L := S.L) (j := S.toDomSeq.sc x) (U := U) (β := β) (f := f)
      (P := fun i y y' => y = x ∧ P' i y y')
    rw [le_div_iff₀ hl2]
    calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U'.hol γ') (f i x') - f i x‖ * sp S.L S.k j ^ 2
        ≤ holderNormOn S.L (S.toDomSeq.sc x) U β f (fun i y y' => y = x ∧ P' i y y') * sp S.L S.k j ^ 2 :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hl2.le
      _ ≤ holderNormOn S.L (S.toDomSeq.sc x) U β f (fun i y y' => y = x ∧ P' i y y') *
          vectorBlockSpacing S x ^ 2 := mul_le_mul_of_nonneg_left hax2 hH0
      _ = vectorBlockSpacing S x ^ 2 *
          holderNormOn S.L (S.toDomSeq.sc x) U β f (fun i y y' => y = x ∧ P' i y y') := mul_comm _ _
      _ ≤ γ := h3
  have := mul_le_mul_of_nonneg_left hH hl2.le
  rwa [mul_div_cancel₀ _ hl2.ne'] at this

/-- **The hypothesis (c) of `prop:localised-action`(vi) gives (c) of `lem:regular-membership` at scale `j` on `X`** (see
the module documentation). -/
theorem isOfSize_of_localSize (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) {βd : ℝ} (hβ : 0 ≤ βd)
    {X Ysh Yt : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Ysh) (hXYt : X ⊆ Yt) {j : ℕ} (hjk : j ≤ S.k)
    (hXj : ∀ x ∈ fineSet S X, S.ef x ∈ S.Ω j)
    {U U' : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = U μ x)
    {J J' : Form1 N (SequenceAverages.N0 S)} (hJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → J' μ x = J μ x)
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hKm : ∀ μ ν x, K μ ν x ∈ G.lieC) (hψm : ∀ x, ψ x ∈ G.lieC) (hpm : ∀ μ x, p μ x ∈ G.lieC)
    (heq : ∀ μ x, IsInteriorBond S (fineSet S Ysh) μ x →
      J μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + p μ x)
    {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (hloc : WalkFamilies.LocalSizeAt Yt U βd γ₀ K ψ p) :
    IsOfSize S hG βd X U' j γ₀ J' := by
  have hfY : fineSet S X ⊆ fineSet S Ysh := preimage_mono hXY
  have hfT : fineSet S X ⊆ fineSet S Yt := preimage_mono hXYt
  have hloc' : ∀ x ∈ fineSet S X, _ := fun x hx => by
    have h := hloc x (hfT hx)
    dsimp only at h
    exact h
  have h0sq : ∀ μ ν, (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := fun μ ν => by simp [squareOffsets]
  have h0site : (0 : Fin 4 → ℤ) ∈ siteOffsets := by simp [siteOffsets]
  have hhol : ∀ (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty), (0 : Fin 4 → ℤ) ∈ O →
      ∀ x x' γ, pairBox S O hO x x' ⊆ X → Blocks.d1 x x' ≤ S.L ^ j → Transports.IsShortest x x' γ →
        pairBox S O hO x x' ⊆ Yt ∧ U'.hol γ = U.hol γ :=
    fun O hO h0 x x' γ hbox hd hγ' =>
      ⟨hbox.trans hXYt, hol_of_pairBox S hO h0 hγ' (fourD1_lt S hjk hd) hbox hU⟩
  refine ⟨hγ₀, K, ψ, p,
    { K_mem := fun μ ν x _ _ => hKm μ ν x
      ψ_mem := fun x _ => hψm x
      p_mem := fun μ x _ => hpm μ x
      eq := fun μ x hI => ?_
      K_sup := ?_
      K_holder := ?_
      ψ_sup := ?_
      ψ_holder := ?_
      p_sup := ?_ }⟩
  · obtain ⟨e1, e2⟩ := Ds2_D0_interior S hU hI K ψ
    rw [hJ μ x hI.1, heq μ x (interior_mono S hfY hI), e1, e2]
  · exact sp_pow_supOn_le S hγ₀ (fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => q.2.2)
      (fun q hq => hXj _ hq.2.1) (fun q hq => (hloc' q.2.2 hq.2.1).1 q.1 q.2.1 hq.1 (plaqIn_mono S hfT hq.2))
      fun _ => norm_nonneg _
  · exact sp_sq_holderNormOn_le S hβ hγ₀ hXj
      (fun q x x' hq => hq.2 (self_mem_pairBox S _ (h0sq q.1 q.2) x x'))
      (fun q x x' γ hq hd hγ' =>
        let r := hhol _ _ (h0sq q.1 q.2) x x' γ hq.2 hd hγ'
        ⟨⟨hq.1, r.1⟩, r.2⟩)
      fun x hx => (hloc' x hx).2.1
  · exact sp_pow_supOn_le S hγ₀ (fun x => x) (fun x hx => hXj x hx) (fun x hx => (hloc' x hx).2.2.1)
      fun _ => norm_nonneg _
  · exact sp_sq_holderNormOn_le S hβ hγ₀ hXj
      (fun _ x x' hq => hq (self_mem_pairBox S _ h0site x x'))
      (fun _ x x' γ hq hd hγ' => hhol _ _ h0site x x' γ hq hd hγ')
      fun x hx => (hloc' x hx).2.2.2.1
  · exact sp_pow_supOn_le S hγ₀ (fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2)
      (fun q hq => hXj _ hq.1.1) (fun q hq => (hloc' q.2 hq.1.1).2.2.2.2 q.1 (interior_mono S hfT hq))
      fun _ => norm_nonneg _

end RetainedSmallField
end CoreLean

end
