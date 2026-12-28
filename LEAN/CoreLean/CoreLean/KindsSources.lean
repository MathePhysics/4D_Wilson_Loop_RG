module

public import CoreLean.RetainedUnitPoincare
public import CoreLean.WalkLemmaStatements
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# `lem:kinds-weighted`: `eq:kinds-norms` for sources in divergence form

BALABAN_CORE.tex, `eq:kinds-norms`, the first comparison `‖𝔰‖_{(-3),ϖ} ≤ ‖𝔰‖_{β,ϖ}`, against the norm of the sources of
the triple of `prop:triple-set` in the formalisation, `retainedTripleSetSourceNorm Y U w β`, whose Hölder parts are
formed over the sites of `Y` and the pairs of them at a distance `d₁ ≤ L^j`, while the block norm `divKind β` reads all
the pairs of the window `Δ̃(y)`. At a point whose window lies in `Y`, for a source vanishing off `Y`, the pairs at
`d₁ ≤ L^j` are pairs of the triple's norm and the others cost `(Γ + 1)` times the supremum (`(d₁/L^j)^{-β} ≤ 1`), `Γ` a
bound of the transports along the shortest paths of the window.
* `tripleModulus_bdd`, `holderPart_le`, `valuePart_le`, `divBlock_le_sourceNorm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SmallFieldBlocks Transports SFBounds

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

omit [NeZero N] in
/-- The modulus set of the triple's Hölder norm at a point is finite, hence bounded. -/
lemma tripleModulus_bdd {ι : Type} [Fintype ι] (Y : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (β : ℝ) (F : ι → Fine → Mat) (y : Bp S) :
    BddAbove {t | ∃ i x x' path, x ∈ {z : Fine | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧
      x' ∈ {z : Fine | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) * ‖Ad (V.hol path) (F i x') - F i x‖} := by
  classical
  let D0 : ℕ := Finset.univ.sup fun p : Fine × Fine => Blocks.d1 p.1 p.2
  let G : (ι × Fine × Fine) × List (Bond (SequenceAverages.N0 S)) → ℝ := fun q =>
    ((Blocks.d1 q.1.2.1 q.1.2.2 : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
      ‖Ad (V.hol q.2) (F q.1.1 q.1.2.2) - F q.1.1 q.1.2.1‖
  have hfin : (G '' ((Set.univ : Set (ι × Fine × Fine)) ×ˢ
      {l : List (Bond (SequenceAverages.N0 S)) | l.length ≤ D0})).Finite :=
    (Set.finite_univ.prod (List.finite_length_le _ _)).image G
  refine hfin.subset ?_ |>.bddAbove
  rintro _ ⟨i, x, x', γ, -, -, -, -, hγ, rfl⟩
  refine ⟨((i, x, x'), γ), ⟨Set.mem_univ _, ?_⟩, rfl⟩
  show γ.length ≤ D0
  rw [hγ.2.2]
  exact Finset.le_sup (f := fun p : Fine × Fine => Blocks.d1 p.1 p.2) (Finset.mem_univ (x, x'))

omit [NeZero N] in
/-- **A Hölder part of the block norm of a source** against the triple's Hölder norm (see the module documentation):
`ϖ(y)a_y²(sup_{Δ̃(y)}|F| + [F]_{β;Δ̃(y)}) ≤ (Γ + 2)·‖F‖^{Y}_{(-2),ϖ,β}`. -/
lemma holderPart_le {ι : Type} [Fintype ι] (Y : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    {β : ℝ} (hβ : 0 ≤ β) (F : ι → Fine → Mat) {w : Bp S → ℝ} (hw : ∀ y, 0 < w y) (y : Bp S)
    (hY : ∀ x ∈ blockTilde y, S.ef x ∈ Y) {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ x x' γ, x ∈ blockTilde y → x' ∈ blockTilde y → IsShortest x x' γ → ∀ Z : Mat,
      ‖Ad (U.hol γ) Z‖ ≤ Γ * ‖Z‖) :
    w y * vectorBlockSpacing S y.1 ^ 2 * (supSet F (blockTilde y) + localHolder U β F y) ≤
      (Γ + 2) * retainedTripleSetHolder Y U w β (-2) F := by
  classical
  set j := S.toDomSeq.sc y.1 with hj
  let C : Set Fine := {z | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ j}
  set v := sSup {t | ∃ i x, x ∈ C ∧ t = ‖F i x‖} with hv
  set m := sSup {t | ∃ i x x' path, x ∈ C ∧ x' ∈ C ∧ x ≠ x' ∧ Blocks.d1 x x' ≤ S.L ^ j ∧ IsShortest x x' path ∧
    t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol path) (F i x') - F i x‖} with hm
  have hwin : ∀ x ∈ blockTilde y, x ∈ C := fun x hx => ⟨hY x hx, by
    have : Blocks.dinf x y.1 < S.L ^ j := hx
    rwa [Blocks.dinf_comm]⟩
  have hvb : BddAbove {t | ∃ i x, x ∈ C ∧ t = ‖F i x‖} :=
    ((Set.finite_range fun q : ι × Fine => ‖F q.1 q.2‖).subset (by
      rintro _ ⟨i, x, -, rfl⟩; exact ⟨(i, x), rfl⟩)).bddAbove
  have hv0 : 0 ≤ v := Real.sSup_nonneg (by rintro _ ⟨i, x, -, rfl⟩; exact norm_nonneg _)
  have hm0 : 0 ≤ m := Real.sSup_nonneg (by
    rintro _ ⟨i, x, x', γ, -, -, -, -, -, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _) (norm_nonneg _))
  have hFv : ∀ i, ∀ x ∈ blockTilde y, ‖F i x‖ ≤ v := fun i x hx => le_csSup hvb ⟨i, x, hwin x hx, rfl⟩
  -- the supremum over the window
  have hsup : supSet F (blockTilde y) ≤ v := by
    refine Real.sSup_le ?_ hv0
    rintro _ ⟨x, hx, rfl⟩
    exact (pi_norm_le_iff_of_nonneg hv0).2 fun i => hFv i x hx
  -- the modulus over the window
  have hloc : localHolder U β F y ≤ m + (Γ + 1) * v := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨i, x, x', γ, hx, hx', hne, hγ, rfl⟩
    have hB : ‖Ad (U.hol γ) (F i x') - F i x‖ ≤ (Γ + 1) * v := by
      calc ‖Ad (U.hol γ) (F i x') - F i x‖ ≤ ‖Ad (U.hol γ) (F i x')‖ + ‖F i x‖ := norm_sub_le _ _
        _ ≤ Γ * v + v := add_le_add ((hΓ x x' γ hx hx' hγ _).trans
            (mul_le_mul_of_nonneg_left (hFv i x' hx') hΓ0)) (hFv i x hx)
        _ = (Γ + 1) * v := by ring
    have haB : WalkLocal.aB S y = (S.L : ℝ) ^ j := rfl
    rw [haB]
    by_cases hd : Blocks.d1 x x' ≤ S.L ^ j
    · have := le_csSup (tripleModulus_bdd Y U β F y) ⟨i, x, x', γ, hwin x hx, hwin x' hx', hne, hd, hγ, rfl⟩
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Γ + 1) hv0]
    · have hd' : (1 : ℝ) ≤ (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := by
        rw [le_div_iff₀ (pow_pos (by exact_mod_cast S.Lpos) _), one_mul]
        exact_mod_cast (not_le.mp hd).le
      have hf1 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hd' (by linarith)
      calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) (F i x') - F i x‖
          ≤ 1 * ((Γ + 1) * v) := mul_le_mul hf1 hB (norm_nonneg _) zero_le_one
        _ ≤ m + (Γ + 1) * v := by linarith
  -- the term of the triple's norm at `y`
  have hterm : w y * (a0 S * WalkLocal.aB S y) ^ (-(-2 : ℝ)) * (v + m) ≤ retainedTripleSetHolder Y U w β (-2) F := by
    unfold retainedTripleSetHolder
    exact le_ciSup (f := fun y : Bp S => w y * (a0 S * WalkLocal.aB S y) ^ (-(-2 : ℝ)) *
      (sSup {t | ∃ i x, x ∈ {z : Fine | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧ t = ‖F i x‖} +
       sSup {t | ∃ i x x' path, x ∈ {z : Fine | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧
         x' ∈ {z : Fine | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧ x ≠ x' ∧
         Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
         t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
           ‖Ad (U.hol path) (F i x') - F i x‖}))
      (Set.finite_range _).bddAbove y
  have hsp : (a0 S * WalkLocal.aB S y) ^ (-(-2 : ℝ)) = vectorBlockSpacing S y.1 ^ 2 := by
    rw [neg_neg]
    have : a0 S * WalkLocal.aB S y = vectorBlockSpacing S y.1 := by simp only [WalkLocal.aB, vectorBlockSpacing]
    rw [this]
    exact_mod_cast Real.rpow_natCast _ 2
  rw [hsp] at hterm
  have hc : 0 ≤ w y * vectorBlockSpacing S y.1 ^ 2 := mul_nonneg (hw y).le (sq_nonneg _)
  calc w y * vectorBlockSpacing S y.1 ^ 2 * (supSet F (blockTilde y) + localHolder U β F y)
      ≤ w y * vectorBlockSpacing S y.1 ^ 2 * (v + (m + (Γ + 1) * v)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsup hloc) hc
    _ ≤ (Γ + 2) * (w y * vectorBlockSpacing S y.1 ^ 2 * (v + m)) := by
        have : v + (m + (Γ + 1) * v) ≤ (Γ + 2) * (v + m) := by nlinarith
        nlinarith
    _ ≤ (Γ + 2) * retainedTripleSetHolder Y U w β (-2) F :=
        mul_le_mul_of_nonneg_left hterm (by linarith)

omit [NeZero N] in
/-- **The value part of the block norm of a source**: `ϖ(y)a_y³ sup_{Δ(y)}|p| ≤ ‖p‖^{Y}_{(-3),ϖ}` for `p` vanishing off
`Y`; the sites of the block of `y` have the determining point `y`. -/
lemma valuePart_le (Y : Set (Tor (ellT S.L S.mT))) {w : Bp S → ℝ} (hw : ∀ y, 0 < w y) (p : Fin 4 → Fine → Mat)
    (hp : ∀ i x, S.ef x ∉ Y → p i x = 0) (y : Bp S) :
    w y * vectorBlockSpacing S y.1 ^ 3 * supSet p (blockOf y) ≤ retainedTripleSetValue Y w (-3) p := by
  classical
  have hc : 0 < w y * vectorBlockSpacing S y.1 ^ 3 := mul_pos (hw y) (pow_pos (vectorBlockSpacing_pos S _) 3)
  have hV0 : 0 ≤ retainedTripleSetValue Y w (-3) p := Real.sSup_nonneg (by
    rintro _ ⟨i, x, -, rfl⟩
    exact mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _))
  have hVb : BddAbove {t | ∃ i x, S.ef x ∈ Y ∧
      t = landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ)) * ‖p i x‖} :=
    ((Set.finite_range fun q : Fin 4 × Fine =>
      landauSiteWeight w q.2 * vectorBlockSpacing S q.2 ^ (-(-3 : ℝ)) * ‖p q.1 q.2‖).subset (by
        rintro _ ⟨i, x, -, rfl⟩; exact ⟨(i, x), rfl⟩)).bddAbove
  rw [mul_comm, ← le_div_iff₀ hc]
  refine Real.sSup_le ?_ (div_nonneg hV0 hc.le)
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hV0 hc.le)).2 fun i => ?_
  rw [le_div_iff₀ hc]
  by_cases hxY : S.ef x ∈ Y
  · have hbc : SmallFieldBlocks.bc S.toDomSeq x = y.1 := RetainedUnit.bc_eq_of_mem_blockC S y hx
    have hwx : landauSiteWeight w x = w y := by
      simp only [landauSiteWeight]
      congr 1
      exact Subtype.ext hbc
    have hsx : vectorBlockSpacing S x = vectorBlockSpacing S y.1 := by
      simp only [vectorBlockSpacing]
      rw [← hbc, SmallFieldBlocks.sc_bc]
    have hmem := le_csSup hVb ⟨i, x, hxY, rfl⟩
    have e : vectorBlockSpacing S x ^ (-(-3 : ℝ)) = vectorBlockSpacing S y.1 ^ 3 := by
      rw [neg_neg, hsx]; exact_mod_cast Real.rpow_natCast _ 3
    rw [hwx, e] at hmem
    calc ‖p i x‖ * (w y * vectorBlockSpacing S y.1 ^ 3) = w y * vectorBlockSpacing S y.1 ^ 3 * ‖p i x‖ := by ring
      _ ≤ _ := hmem
  · rw [hp i x hxY, norm_zero, zero_mul]
    exact hV0

omit [NeZero N] in
/-- **`eq:kinds-norms` for sources in divergence form** at a point whose window lies in `Y`, for a source vanishing off
`Y`: `ϖ(y)a_y³[𝔰]_y ≤ (Γ + 2)‖𝔰‖^{Y}_{β,ϖ}`. -/
lemma divBlock_le_sourceNorm (Y : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) {β : ℝ}
    (hβ : 0 ≤ β) {w : Bp S → ℝ} (hw : ∀ y, 0 < w y)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (hs : ∀ x, S.ef x ∉ Y → (∀ i j, s.1 i j x = 0) ∧ s.2.1 x = 0 ∧ ∀ i, s.2.2 i x = 0) (y : Bp S)
    (hY : ∀ x ∈ blockTilde y, S.ef x ∈ Y) {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ x x' γ, x ∈ blockTilde y → x' ∈ blockTilde y → IsShortest x x' γ → ∀ Z : Mat,
      ‖Ad (U.hol γ) Z‖ ≤ Γ * ‖Z‖) :
    w y * vectorBlockSpacing S y.1 ^ 3 * (divKind β).blk U s y ≤
      (Γ + 2) * retainedTripleSetSourceNorm Y U w β s := by
  have h1 := holderPart_le Y U hβ (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) hw y hY hΓ0 hΓ
  have h2 := holderPart_le Y U hβ (fun _ : Unit => s.2.1) hw y hY hΓ0 hΓ
  have h3 := valuePart_le Y hw s.2.2 (fun i x hx => (hs x hx).2.2 i) y
  have hV0 : 0 ≤ retainedTripleSetValue Y w (-3) s.2.2 := le_trans
    (mul_nonneg (mul_nonneg (hw y).le (pow_nonneg (vectorBlockSpacing_pos S _).le 3))
      (Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _))) h3
  have hsp : vectorBlockSpacing S y.1 ^ 3 * (a0 S * WalkLocal.aB S y)⁻¹ = vectorBlockSpacing S y.1 ^ 2 := by
    have : a0 S * WalkLocal.aB S y = vectorBlockSpacing S y.1 := by simp only [WalkLocal.aB, vectorBlockSpacing]
    rw [this]
    field_simp [(vectorBlockSpacing_pos S y.1).ne']
  show w y * vectorBlockSpacing S y.1 ^ 3 * (supSet s.2.2 (blockOf y) + (a0 S * WalkLocal.aB S y)⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
        supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y)) ≤
    (Γ + 2) * (retainedTripleSetHolder Y U w β (-2) (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) +
      retainedTripleSetHolder Y U w β (-2) (fun _ : Unit => s.2.1) + retainedTripleSetValue Y w (-3) s.2.2)
  have e : w y * vectorBlockSpacing S y.1 ^ 3 * (supSet s.2.2 (blockOf y) + (a0 S * WalkLocal.aB S y)⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
        supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y)) =
      w y * vectorBlockSpacing S y.1 ^ 3 * supSet s.2.2 (blockOf y) +
      w y * (vectorBlockSpacing S y.1 ^ 3 * (a0 S * WalkLocal.aB S y)⁻¹) *
        (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
          localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y) +
      w y * (vectorBlockSpacing S y.1 ^ 3 * (a0 S * WalkLocal.aB S y)⁻¹) *
        (supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y) := by ring
  rw [e, hsp]
  have hΓ2 : (1 : ℝ) ≤ Γ + 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hΓ2 hV0]

end WalkFamilies
end CoreLean

end
